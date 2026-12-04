use crate::ext::Extensions;
use crate::grammar::Vocabulary;
use crate::{Error, ErrorKind, Result};
use std::collections::{HashMap, HashSet};
use std::ffi::OsString;
use std::fmt;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

const MAX_DEPTH: usize = 512;
const MAX_NODES: usize = 1_000_000;

#[derive(Debug, PartialEq, Eq)]
enum NamePart {
    Text(String),
    Number(String),
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Name(Vec<NamePart>);

impl Name {
    pub(crate) fn is(&self, expected: &str) -> bool {
        self.0
            .iter()
            .map(|part| match part {
                NamePart::Text(text) => Some(text.as_str()),
                NamePart::Number(_) => None,
            })
            .eq(expected.split('.').map(Some))
            || (self.0.iter().all(|part| matches!(part, NamePart::Text(_)))
                && self.to_string() == expected)
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (index, part) in self.0.iter().enumerate() {
            if index != 0 {
                f.write_str(".")?;
            }
            match part {
                NamePart::Text(text) => f.write_str(text)?,
                NamePart::Number(number) => f.write_str(number)?,
            }
        }
        Ok(())
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Preresolved {
    Namespace(Name),
    Declaration(Name, Vec<String>),
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Syntax {
    Missing,
    Atom(String),
    Ident {
        raw: String,
        value: Name,
        preresolved: Vec<Preresolved>,
    },
    Node {
        kind: Name,
        children: Vec<Syntax>,
    },
}

impl Syntax {
    pub(crate) fn is(&self, expected: &str) -> bool {
        matches!(self, Self::Node { kind, .. } if kind.is(expected))
    }

    pub(crate) fn node(&self, expected: &str, count: usize) -> Result<&[Self]> {
        match self {
            Self::Node { kind, children } if kind.is(expected) && children.len() == count => {
                Ok(children)
            }
            _ => Err(self.unsupported()),
        }
    }

    pub(crate) fn list(&self) -> Result<&[Self]> {
        match self {
            Self::Node { kind, children } if kind.is("null") => Ok(children),
            _ => Err(self.unsupported()),
        }
    }

    pub(crate) fn empty(&self) -> Result<()> {
        if let Some(first) = self.list()?.first() {
            let error = first.unsupported();
            return Err(Error::new(
                error.kind,
                format!("unexpected optional syntax: {}", error.message),
            ));
        }
        Ok(())
    }

    pub(crate) fn unsupported(&self) -> Error {
        let detail = match self {
            Self::Node { kind, .. } => format!("syntax node {kind}"),
            Self::Missing => "missing syntax".to_owned(),
            Self::Atom(text) => format!("atom {text:?} in this position"),
            Self::Ident { raw, .. } => format!("identifier {raw:?} in this position"),
        };
        Error::new(ErrorKind::Unsupported, detail)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Leaf {
    pub(crate) text: String,
    pub(crate) range: Range<usize>,
    pub(crate) opaque: bool,
}

/// A grammar in force: the token table and the members of each syntax
/// category. Scoped syntax comes and goes with the namespaces a file opens.
#[derive(Debug, Default)]
pub(crate) struct Available {
    pub(crate) tokens: HashSet<String>,
    /// The declarations of the parsers of each category.
    pub(crate) members: HashMap<String, HashSet<String>>,
}

/// The syntax after an `open … in`, which Lean reads with the scoped syntax
/// of the opened namespaces in force.
#[derive(Debug)]
pub(crate) struct Zone {
    /// From the first byte of its first token to the end of its last.
    pub(crate) bytes: Range<usize>,
    pub(crate) grammar: usize,
}

pub(crate) struct Parsed {
    pub(crate) tree: Syntax,
    pub(crate) leaves: Vec<Leaf>,
    /// The grammars the module was parsed with.
    pub(crate) grammars: Vec<Available>,
    /// The grammar of the header.
    pub(crate) header: usize,
    /// For each command, the grammar it starts with.
    pub(crate) uses: Vec<usize>,
    pub(crate) zones: Vec<Zone>,
    /// On-demand extracted grammar data for non-bundled parsers in force.
    pub(crate) extra_grammar: String,
}

pub(crate) fn hex_encode(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    if bytes.is_empty() {
        return "-".to_owned();
    }
    let mut result = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        result.push(char::from(DIGITS[usize::from(byte / 16)]));
        result.push(char::from(DIGITS[usize::from(byte % 16)]));
    }
    result
}

fn protocol(message: impl Into<String>) -> Error {
    Error::new(ErrorKind::Frontend, message)
}

fn hex_bytes(field: &str) -> Result<Vec<u8>> {
    if field == "-" {
        return Ok(Vec::new());
    }
    fn digit(byte: u8) -> Result<u8> {
        match byte {
            b'0'..=b'9' => Ok(byte - b'0'),
            b'a'..=b'f' => Ok(byte - b'a' + 10),
            _ => Err(protocol("non-hexadecimal frontend string")),
        }
    }
    if !field.len().is_multiple_of(2) {
        return Err(protocol("odd frontend hexadecimal length"));
    }
    field
        .as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| Ok(16 * digit(pair[0])? + digit(pair[1])?))
        .collect()
}

fn hex_decode(field: &str) -> Result<String> {
    String::from_utf8(hex_bytes(field)?)
        .map_err(|error| protocol(format!("frontend UTF-8: {error}")))
}

struct Decoder<'a> {
    fields: std::str::SplitAsciiWhitespace<'a>,
    source: &'a str,
    nodes: usize,
    leaves: Vec<Leaf>,
    vocabulary: &'a Vocabulary,
    extensions: &'a Extensions,
}

impl<'a> Decoder<'a> {
    fn field(&mut self) -> Result<&'a str> {
        self.fields
            .next()
            .ok_or_else(|| protocol("truncated frontend response"))
    }

    fn number(&mut self) -> Result<usize> {
        self.field()?
            .parse()
            .map_err(|_| protocol("invalid frontend integer"))
    }

    fn count(&mut self) -> Result<usize> {
        let count = self.number()?;
        if count > MAX_NODES {
            return Err(Error::new(
                ErrorKind::Unsupported,
                format!("syntax collection exceeds {MAX_NODES} entries"),
            ));
        }
        Ok(count)
    }

    fn text(&mut self) -> Result<String> {
        hex_decode(self.field()?)
    }

    /// A set of positions in a list of `count` names: a bit for each, eight
    /// to a byte, the lowest first.
    fn positions(&mut self, count: usize) -> Result<Vec<usize>> {
        let bytes = hex_bytes(self.field()?)?;
        if bytes.len() != count.div_ceil(8) {
            return Err(protocol("the frontend lists another number of names"));
        }
        let positions: Vec<usize> = (0..8 * bytes.len())
            .filter(|index| bytes[index / 8] >> (index % 8) & 1 != 0)
            .collect();
        if positions.last().is_some_and(|&last| last >= count) {
            return Err(protocol(
                "the frontend names a position past the end of the list",
            ));
        }
        Ok(positions)
    }

    /// A grammar in force. The names the vocabulary lists come as their
    /// positions in it, and any other in full.
    fn available(&mut self) -> Result<Available> {
        let vocabulary = self.vocabulary;
        let mut available = Available::default();
        for position in self.positions(vocabulary.tokens.len())? {
            available
                .tokens
                .insert(vocabulary.tokens[position].to_owned());
        }
        for _ in 0..self.count()? {
            available.tokens.insert(self.text()?);
        }
        for position in self.positions(vocabulary.members.len())? {
            let (category, member) = vocabulary.members[position];
            match available.members.get_mut(category) {
                Some(members) => members.insert(member.to_owned()),
                None => available
                    .members
                    .entry(category.to_owned())
                    .or_default()
                    .insert(member.to_owned()),
            };
        }
        for _ in 0..self.count()? {
            let category = self.text()?;
            let member = self.text()?;
            available
                .members
                .entry(category)
                .or_default()
                .insert(member);
        }
        Ok(available)
    }

    fn name(&mut self, depth: usize) -> Result<Name> {
        if depth > MAX_DEPTH {
            return Err(Error::new(
                ErrorKind::Unsupported,
                "syntax name exceeds depth 256",
            ));
        }
        let tag = self.field()?;
        if tag == "z" {
            return Ok(Name(Vec::new()));
        }
        if tag != "s" && tag != "u" {
            return Err(protocol("unknown frontend name tag"));
        }
        let mut name = self.name(depth + 1)?;
        name.0.push(if tag == "s" {
            NamePart::Text(self.text()?)
        } else {
            let number = self.field()?;
            if number.is_empty() || !number.bytes().all(|byte| byte.is_ascii_digit()) {
                return Err(protocol("invalid numeric name component"));
            }
            NamePart::Number(number.to_owned())
        });
        Ok(name)
    }

    fn leaf(&mut self, text: &str) -> Result<()> {
        let range = match self.field()? {
            "p" => Some(self.number()?..self.number()?),
            "x" => None,
            _ => return Err(protocol("unknown frontend source span tag")),
        };
        if text.is_empty() {
            if range.is_some_and(|range| !range.is_empty()) {
                return Err(protocol("nonempty span on an empty syntax leaf"));
            }
        } else {
            let range = range
                .ok_or_else(|| Error::new(ErrorKind::Unsupported, "non-original source token"))?;
            self.leaves.push(Leaf {
                text: text.to_owned(),
                range,
                opaque: false,
            });
        }
        Ok(())
    }

    fn syntax(&mut self, depth: usize) -> Result<Syntax> {
        self.nodes += 1;
        if depth > MAX_DEPTH || self.nodes > MAX_NODES {
            return Err(Error::new(
                ErrorKind::Unsupported,
                format!("syntax exceeds depth {MAX_DEPTH} or {MAX_NODES} nodes"),
            ));
        }
        match self.field()? {
            "m" => Ok(Syntax::Missing),
            "a" => {
                let value = self.text()?;
                self.leaf(&value)?;
                Ok(Syntax::Atom(value))
            }
            "i" => {
                let raw = self.text()?;
                let value = self.name(0)?;
                let count = self.count()?;
                let mut preresolved = Vec::with_capacity(count);
                for _ in 0..count {
                    preresolved.push(match self.field()? {
                        "N" => Preresolved::Namespace(self.name(0)?),
                        "D" => {
                            let name = self.name(0)?;
                            let count = self.count()?;
                            let fields = (0..count)
                                .map(|_| self.text())
                                .collect::<Result<Vec<_>>>()?;
                            Preresolved::Declaration(name, fields)
                        }
                        _ => return Err(protocol("unknown preresolution tag")),
                    });
                }
                self.leaf(&raw)?;
                Ok(Syntax::Ident {
                    raw,
                    value,
                    preresolved,
                })
            }
            "n" => {
                let kind = self.name(0)?;
                let count = self.count()?;
                let start = self.leaves.len();
                let mut children = Vec::with_capacity(count);
                let mut choice_end = start;
                for i in 0..count {
                    children.push(self.syntax(depth + 1)?);
                    if kind.is("choice") {
                        if i == 0 {
                            choice_end = self.leaves.len();
                        } else {
                            if self.leaves[start..choice_end] != self.leaves[choice_end..] {
                                return Err(Error::new(
                                    ErrorKind::Unsupported,
                                    "Lean syntax alternatives have different source tokens",
                                ));
                            }
                            self.leaves.truncate(choice_end);
                        }
                    }
                }
                let node = Syntax::Node { kind, children };
                if let Syntax::Node { kind, children } = &node
                    && (kind.is("Lean.Parser.Command.docComment")
                        || kind.is("Lean.Parser.Command.moduleDoc"))
                    && matches!(children.as_slice(), [Syntax::Atom(_), body] if body.is("Lean.Parser.Command.commentBody"))
                {
                    self.join_documentation_leaves(start)?;
                } else if self.extensions.opaque_token(&node).is_some() {
                    self.join_opaque_leaves(start)?;
                }
                Ok(node)
            }
            _ => Err(protocol("unknown frontend syntax tag")),
        }
    }

    fn join_opaque_leaves(&mut self, start: usize) -> Result<()> {
        let leaves = &self.leaves[start..];
        let (Some(first), Some(last)) = (leaves.first(), leaves.last()) else {
            return Err(protocol("missing opaque node tokens"));
        };
        if first.range.start > last.range.end {
            return Err(protocol("invalid opaque node span"));
        }
        let range = first.range.start..last.range.end;
        let text = self
            .source
            .get(range.clone())
            .ok_or_else(|| protocol("invalid opaque node span"))?;
        self.leaves.truncate(start);
        self.leaves.push(Leaf {
            text: text.to_owned(),
            range,
            opaque: true,
        });
        Ok(())
    }

    fn join_documentation_leaves(&mut self, start: usize) -> Result<()> {
        let leaves = &self.leaves[start..];
        let [open, .., close] = leaves else {
            return Err(protocol("missing documentation delimiters"));
        };
        if !matches!(open.text.as_str(), "/-!" | "/--") || close.text != "-/" {
            return Err(protocol("invalid documentation delimiters"));
        }
        let range = open.range.start..close.range.end;
        let text = self
            .source
            .get(range.clone())
            .ok_or_else(|| protocol("invalid documentation span"))?;
        let mut end = range.start;
        for leaf in leaves {
            if self.source.get(leaf.range.clone()) != Some(leaf.text.as_str())
                || !self.source.get(end..leaf.range.start).is_some_and(|gap| {
                    gap.bytes()
                        .all(|b| matches!(b, b' ' | b'\t' | b'\n' | b'\r'))
                })
            {
                return Err(protocol("non-lossless documentation tokens"));
            }
            end = leaf.range.end;
        }
        self.leaves.truncate(start);
        self.leaves.push(Leaf {
            text: text.to_owned(),
            range,
            opaque: false,
        });
        Ok(())
    }
}

/// The Lean release whose parser the frontend runs. The grammar data must be
/// generated from the same one.
pub(crate) const LEAN_VERSION: &str = "4.36.0";

const EMBEDDED_FRONTEND: &[u8] = include_bytes!(env!("CANOLEAN_FRONTEND"));
const EMBEDDED_FRONTEND_HASH: &str = env!("CANOLEAN_FRONTEND_HASH");
const FRONTEND_BINARY_NAME: &str = if cfg!(windows) {
    "canolean-frontend.exe"
} else {
    "canolean-frontend"
};

fn non_empty_env(name: &str) -> Option<OsString> {
    std::env::var_os(name).filter(|value| !value.is_empty())
}

fn user_cache_directories() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Some(xdg) = non_empty_env("XDG_CACHE_HOME") {
        dirs.push(PathBuf::from(xdg).join("canolean"));
    } else if let Some(home) = non_empty_env("HOME") {
        dirs.push(PathBuf::from(home).join(".cache").join("canolean"));
    }
    #[cfg(windows)]
    if let Some(local) = non_empty_env("LOCALAPPDATA") {
        dirs.push(PathBuf::from(local).join("canolean"));
    }
    dirs
}

/// Checks that an existing path is a real, non-world-writable directory.
fn check_existing_cache_dir(dir: &Path) -> std::io::Result<()> {
    let meta = fs::symlink_metadata(dir)?;
    if !meta.file_type().is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            "cache path is not a regular directory",
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if (meta.permissions().mode() & 0o002) != 0 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::PermissionDenied,
                "cache directory is world-writable",
            ));
        }
    }
    Ok(())
}

/// Ensures `dir` is a real, non-world-writable directory, creating it with
/// owner-only permissions when absent.
fn ensure_safe_cache_dir(dir: &Path) -> std::io::Result<()> {
    match check_existing_cache_dir(dir) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            let mut builder = fs::DirBuilder::new();
            builder.recursive(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            builder.create(dir)
        }
        Err(error) => Err(error),
    }
}

fn create_private_dir(path: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        fs::DirBuilder::new().mode(0o700).create(path)
    }
    #[cfg(not(unix))]
    {
        fs::DirBuilder::new().create(path)
    }
}

/// Creates a process-private `0700` directory inside `temp_dir()` rather than
/// reusing a shared predictable path on multi-user systems.
fn private_temp_cache_dir() -> std::io::Result<PathBuf> {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    if let Some(dir) = DIR.get()
        && check_existing_cache_dir(dir).is_ok()
    {
        return Ok(dir.clone());
    }
    let base = std::env::temp_dir();
    let pid = std::process::id();
    for attempt in 0..64u32 {
        let candidate = base.join(format!("canolean-{pid}-{attempt}"));
        match create_private_dir(&candidate) {
            Ok(()) => {
                if DIR.set(candidate.clone()).is_err()
                    && let Some(existing) = DIR.get()
                    && check_existing_cache_dir(existing).is_ok()
                {
                    let _ = fs::remove_dir(&candidate);
                    return Ok(existing.clone());
                }
                return Ok(candidate);
            }
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error),
        }
    }
    Err(std::io::Error::new(
        std::io::ErrorKind::AlreadyExists,
        "could not create a unique private temporary cache directory",
    ))
}

fn cached_frontend_matches(target: &Path) -> bool {
    let Ok(meta) = fs::symlink_metadata(target) else {
        return false;
    };
    if !meta.file_type().is_file() || meta.len() != EMBEDDED_FRONTEND.len() as u64 {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = meta.permissions().mode();
        if (mode & 0o002) != 0 || (mode & 0o100) == 0 {
            return false;
        }
    }
    fs::read(target).is_ok_and(|bytes| bytes == EMBEDDED_FRONTEND)
}

fn materialize_embedded_in(dir: &Path) -> std::io::Result<PathBuf> {
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    ensure_safe_cache_dir(dir)?;
    let suffix = if cfg!(windows) { ".exe" } else { "" };
    let filename = format!("canolean-frontend-{LEAN_VERSION}-{EMBEDDED_FRONTEND_HASH}{suffix}");
    let target = dir.join(&filename);
    if cached_frontend_matches(&target) {
        return Ok(target);
    }
    let serial = COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp = dir.join(format!(".{filename}.{}.{serial}.tmp", std::process::id()));
    let write_result = (|| -> std::io::Result<()> {
        let mut options = fs::OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o700);
        }
        let mut file = options.open(&tmp)?;
        file.write_all(EMBEDDED_FRONTEND)?;
        drop(file);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&tmp, fs::Permissions::from_mode(0o700))?;
        }
        Ok(())
    })();
    if let Err(error) = write_result {
        let _ = fs::remove_file(&tmp);
        return Err(error);
    }
    match fs::rename(&tmp, &target) {
        Ok(()) => Ok(target),
        Err(error) => {
            let _ = fs::remove_file(&tmp);
            if cached_frontend_matches(&target) {
                return Ok(target);
            }
            Err(error)
        }
    }
}

fn resolve_frontend_executable() -> Result<PathBuf> {
    if let Some(explicit) = non_empty_env("CANOLEAN_FRONTEND") {
        return Ok(PathBuf::from(explicit));
    }
    if let Ok(current_exe) = std::env::current_exe()
        && let Some(dir) = current_exe.parent()
    {
        let sibling = dir.join(FRONTEND_BINARY_NAME);
        if sibling.is_file() {
            return Ok(sibling);
        }
    }
    let build_time = Path::new(env!("CANOLEAN_FRONTEND"));
    if build_time.is_file() {
        return Ok(build_time.to_path_buf());
    }
    for dir in user_cache_directories() {
        if let Ok(path) = materialize_embedded_in(&dir) {
            return Ok(path);
        }
    }
    private_temp_cache_dir()
        .and_then(|dir| materialize_embedded_in(&dir))
        .map_err(|error| {
            protocol(format!(
                "cannot extract embedded Lean frontend in {}: {error}",
                std::env::temp_dir().display()
            ))
        })
}

fn resolve_lean_sysroot() -> Option<PathBuf> {
    if let Some(explicit) = non_empty_env("LEAN_SYSROOT") {
        return Some(PathBuf::from(explicit));
    }
    let build_time = Path::new(env!("CANOLEAN_LEAN_SYSROOT"));
    if build_time.is_dir() {
        return Some(build_time.to_path_buf());
    }
    let elan_home = non_empty_env("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| non_empty_env("HOME").map(|h| PathBuf::from(h).join(".elan")))
        .or_else(|| non_empty_env("USERPROFILE").map(|h| PathBuf::from(h).join(".elan")));
    if let Some(elan) = elan_home {
        let toolchain = elan
            .join("toolchains")
            .join(format!("leanprover--lean4---v{LEAN_VERSION}"));
        if toolchain.is_dir() {
            return Some(toolchain);
        }
    }
    if let Ok(output) = Command::new("lean").arg("--print-prefix").output()
        && output.status.success()
    {
        let prefix = String::from_utf8_lossy(&output.stdout).trim().to_owned();
        if !prefix.is_empty() {
            let path = PathBuf::from(prefix);
            if path.is_dir() {
                return Some(path);
            }
        }
    }
    None
}

pub(crate) fn resolve_bundled_libdir() -> Option<PathBuf> {
    let libdir = resolve_lean_sysroot()?.join("lib").join("lean");
    libdir.is_dir().then_some(libdir)
}

fn prepend_library_path(command: &mut Command, dir: &Path) {
    let var = if cfg!(target_os = "macos") {
        "DYLD_LIBRARY_PATH"
    } else if cfg!(windows) {
        "PATH"
    } else {
        "LD_LIBRARY_PATH"
    };
    let mut value = dir.as_os_str().to_os_string();
    if let Some(existing) = std::env::var_os(var)
        && !existing.is_empty()
    {
        value.push(if cfg!(windows) { ";" } else { ":" });
        value.push(existing);
    }
    command.env(var, value);
}

pub(crate) struct Frontend {
    child: Child,
    stdin: Option<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    finished: bool,
    vocabulary: &'static Vocabulary,
    extensions: Extensions,
}

impl Frontend {
    pub(crate) fn start(bundled_only: bool) -> Result<Self> {
        Self::start_with_search_path(bundled_only, &[])
    }

    pub(crate) fn start_with_search_path(
        bundled_only: bool,
        search_paths: &[PathBuf],
    ) -> Result<Self> {
        if bundled_only && !search_paths.is_empty() {
            return Err(Error::new(
                ErrorKind::Unsupported,
                "--bundled-only cannot be combined with project search paths",
            ));
        }
        let vocabulary = Vocabulary::bundled()?;
        let executable = resolve_frontend_executable()?;
        let mut command = Command::new(&executable);
        if bundled_only {
            command.arg("--bundled-only");
        }
        for path in search_paths {
            let text = path.to_str().ok_or_else(|| {
                Error::new(
                    ErrorKind::Unsupported,
                    format!("non-UTF-8 search path: {}", path.display()),
                )
            })?;
            command
                .arg("--search-path")
                .arg(hex_encode(text.as_bytes()));
        }
        // Prefer the build-time toolchain, or the matching Lean release under
        // elan/PATH if the binary was relocated, and expose its shared library
        // directory so a relocated helper can load `libleanshared`.
        if let Some(sysroot) = resolve_lean_sysroot() {
            command.env("LEAN_SYSROOT", &sysroot);
            let libdir = if cfg!(windows) {
                sysroot.join("bin")
            } else {
                sysroot.join("lib").join("lean")
            };
            if libdir.is_dir() {
                prepend_library_path(&mut command, &libdir);
            }
        }
        let mut child = command
            .env_remove("LEAN_PATH")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|error| protocol(format!("cannot start Lean {LEAN_VERSION}: {error}")))?;
        let stdin = child.stdin.take();
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| protocol("Lean stdout was not piped"))?;
        let mut frontend = Self {
            child,
            stdin,
            stdout: BufReader::new(stdout),
            finished: false,
            vocabulary,
            extensions: Extensions::new(),
        };
        // The frontend names the Lean release it runs and the vocabulary it
        // was built with. A grammar reported by positions in another list
        // would be read as other names.
        let greeting = frontend.line()?;
        let expected = format!(
            "lean-canonical-frontend-v5 {LEAN_VERSION} {:016x}",
            vocabulary.digest
        );
        if greeting.trim_end() != expected {
            return Err(protocol(format!(
                "unexpected Lean frontend greeting: {:?}, not {expected:?}",
                greeting.trim_end()
            )));
        }
        Ok(frontend)
    }

    pub(crate) fn set_extensions(&mut self, extensions: Extensions) {
        self.extensions = extensions;
    }

    fn line(&mut self) -> Result<String> {
        let mut line = String::new();
        if self
            .stdout
            .read_line(&mut line)
            .map_err(|error| protocol(format!("reading Lean frontend: {error}")))?
            == 0
        {
            if let Ok(status) = self.child.wait() {
                self.finished = true;
                return Err(protocol(format!(
                    "Lean frontend exited before replying ({status})"
                )));
            }
            return Err(protocol("Lean frontend exited before replying"));
        }
        Ok(line)
    }

    pub(crate) fn parse(&mut self, source: &str) -> Result<Parsed> {
        let stdin = self
            .stdin
            .as_mut()
            .ok_or_else(|| protocol("Lean frontend already closed"))?;
        writeln!(stdin, "{}", hex_encode(source.as_bytes()))
            .and_then(|()| stdin.flush())
            .map_err(|error| protocol(format!("writing Lean frontend: {error}")))?;
        let line = self.line()?;
        let normalized = crate::normalize_line_endings(source);
        let mut decoder = Decoder {
            fields: line.split_ascii_whitespace(),
            source: &normalized,
            nodes: 0,
            leaves: Vec::new(),
            vocabulary: self.vocabulary,
            extensions: &self.extensions,
        };
        match decoder.field()? {
            "ok" => {
                let mut grammars = Vec::new();
                for _ in 0..decoder.count()? {
                    grammars.push(decoder.available()?);
                }
                let grammar = |decoder: &mut Decoder| {
                    let grammar = decoder.number()?;
                    if grammar >= grammars.len() {
                        return Err(protocol("grammar out of range"));
                    }
                    Ok(grammar)
                };
                let header = grammar(&mut decoder)?;
                let mut uses = Vec::new();
                for _ in 0..decoder.count()? {
                    uses.push(grammar(&mut decoder)?);
                }
                let mut zones = Vec::new();
                for _ in 0..decoder.count()? {
                    let bytes = decoder.number()?..decoder.number()?;
                    zones.push(Zone {
                        bytes,
                        grammar: grammar(&mut decoder)?,
                    });
                }
                let extra_grammar = decoder.text()?;
                let tree = decoder.syntax(0)?;
                if decoder.fields.next().is_some() {
                    return Err(protocol("extra data after frontend syntax"));
                }
                Ok(Parsed {
                    tree,
                    leaves: decoder.leaves,
                    grammars,
                    header,
                    uses,
                    zones,
                    extra_grammar,
                })
            }
            kind @ ("parse" | "unsupported" | "internal") => {
                let message = decoder.text()?;
                if decoder.fields.next().is_some() {
                    return Err(protocol("extra data after frontend error"));
                }
                Err(Error::new(
                    match kind {
                        "parse" => ErrorKind::Parse,
                        "unsupported" => ErrorKind::Unsupported,
                        _ => ErrorKind::Frontend,
                    },
                    message,
                ))
            }
            _ => Err(protocol("unknown frontend response")),
        }
    }

    pub(crate) fn format_verso(
        &mut self,
        opener: &str,
        raw: &str,
        source_col: usize,
        target_col: usize,
    ) -> Result<String> {
        let stdin = self
            .stdin
            .as_mut()
            .ok_or_else(|| protocol("Lean frontend already closed"))?;
        writeln!(
            stdin,
            "verso {source_col} {target_col} {} {}",
            hex_encode(opener.as_bytes()),
            hex_encode(raw.as_bytes()),
        )
        .and_then(|()| stdin.flush())
        .map_err(|error| protocol(format!("writing Lean frontend: {error}")))?;
        let line = self.line()?;
        let mut fields = line.split_ascii_whitespace();
        let status = fields
            .next()
            .ok_or_else(|| protocol("truncated verso response"))?;
        let payload = fields
            .next()
            .ok_or_else(|| protocol("truncated verso response payload"))?;
        if fields.next().is_some() {
            return Err(protocol("extra data in verso response"));
        }
        let decoded = hex_decode(payload)?;
        match status {
            "ok" => Ok(decoded),
            "parse" => Err(Error::new(ErrorKind::Parse, decoded)),
            "unsupported" => Err(Error::new(ErrorKind::Unsupported, decoded)),
            _ => Err(Error::new(ErrorKind::Frontend, decoded)),
        }
    }

    pub(crate) fn finish(mut self) -> Result<()> {
        drop(self.stdin.take());
        let status = self
            .child
            .wait()
            .map_err(|error| protocol(format!("waiting for Lean frontend: {error}")))?;
        self.finished = true;
        if !status.success() {
            return Err(protocol(format!("Lean frontend exited with {status}")));
        }
        Ok(())
    }
}

impl Drop for Frontend {
    fn drop(&mut self) {
        if !self.finished {
            drop(self.stdin.take());
            // Only our child is terminated; errors here cannot replace the original error.
            if let Err(error) = self.child.kill()
                && error.kind() != std::io::ErrorKind::InvalidInput
            {
                eprintln!("canolean: stopping frontend: {error}");
            }
            if let Err(error) = self.child.wait() {
                eprintln!("canolean: reaping frontend: {error}");
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn embedded_frontend_materializes_and_is_reused() {
        let dir = std::env::temp_dir().join(format!("canolean-embed-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let first = materialize_embedded_in(&dir).expect("extract embedded frontend");
        assert!(first.is_file());
        assert_eq!(
            fs::metadata(&first).unwrap().len(),
            EMBEDDED_FRONTEND.len() as u64
        );
        // Second call reuses the cached file without rewriting.
        let second = materialize_embedded_in(&dir).expect("reuse cached frontend");
        assert_eq!(first, second);
        // A same-length tampered cached binary must be overwritten, not reused.
        let tampered = vec![0u8; EMBEDDED_FRONTEND.len()];
        assert_ne!(tampered, EMBEDDED_FRONTEND);
        fs::write(&first, &tampered).unwrap();
        let repaired = materialize_embedded_in(&dir).expect("overwrite tampered frontend");
        assert_eq!(repaired, first);
        assert_eq!(fs::read(&repaired).unwrap(), EMBEDDED_FRONTEND);
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn embedded_frontend_rejects_world_writable_or_symlink_cache_dirs() {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let root =
            std::env::temp_dir().join(format!("canolean-embed-sec-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let writable = root.join("world-writable");
        fs::create_dir_all(&writable).unwrap();
        fs::set_permissions(&writable, fs::Permissions::from_mode(0o777)).unwrap();
        assert_eq!(
            materialize_embedded_in(&writable).unwrap_err().kind(),
            std::io::ErrorKind::PermissionDenied
        );

        let real = root.join("real");
        fs::create_dir_all(&real).unwrap();
        let link = root.join("link");
        symlink(&real, &link).unwrap();
        assert_eq!(
            materialize_embedded_in(&link).unwrap_err().kind(),
            std::io::ErrorKind::PermissionDenied
        );

        let private = private_temp_cache_dir().expect("create private temp cache dir");
        assert_eq!(
            fs::symlink_metadata(&private).unwrap().permissions().mode() & 0o777,
            0o700
        );
        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_dir_all(&private);
    }

    /// A grammar comes as positions in the vocabulary, a bit for each name,
    /// with the names the vocabulary lacks in full.
    #[test]
    fn a_grammar_is_read_from_positions_in_the_vocabulary() {
        let vocabulary = Vocabulary {
            tokens: vec!["a", "b", "c", "d", "e", "f", "g", "h", "i"],
            members: vec![("term", "x"), ("term", "y"), ("tactic", "z")],
            digest: 0,
        };
        let read = |reply: &str| {
            let fields = reply.split_ascii_whitespace();
            Decoder {
                fields,
                source: "",
                nodes: 0,
                leaves: Vec::new(),
                vocabulary: &vocabulary,
                extensions: &Extensions::new(),
            }
            .available()
        };
        let set = |names: &[&str]| {
            names
                .iter()
                .map(|name| (*name).to_owned())
                .collect::<HashSet<String>>()
        };
        // Tokens 0, 2 and 8, then `zz`. Members 0 and 2, then `w` of `term`.
        let available = read("0501 1 7a7a 05 1 7465726d 77").unwrap();
        assert_eq!(available.tokens, set(&["a", "c", "i", "zz"]));
        assert_eq!(available.members.len(), 2);
        assert_eq!(available.members["term"], set(&["x", "w"]));
        assert_eq!(available.members["tactic"], set(&["z"]));
        // A list of another length, and positions past the end of each list.
        for reply in ["05 0 05 0", "0502 0 05 0", "0501 0 08 0"] {
            assert!(read(reply).is_err(), "{reply}");
        }
    }
}
