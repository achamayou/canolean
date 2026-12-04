use canolean::ext::Extensions;
use canolean::{ErrorKind, Formatter, MAX_SOURCE_BYTES};
use std::collections::{HashMap, VecDeque};
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

const HEADER_PEEK_BYTES: usize = 32 * 1024;
const FILE_BASE_WEIGHT: u64 = 16_384;
const WORKER_STARTUP_WEIGHT: u64 = 180_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BatchMode {
    Check,
    InPlace,
}

#[derive(Debug)]
pub(crate) enum FileOutcome {
    Unchanged,
    Changed,
    Error(String),
}

pub(crate) struct FileReport {
    pub(crate) path: PathBuf,
    pub(crate) outcome: FileOutcome,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ImportSpec {
    visibility: u8,
    is_meta: bool,
    is_all: bool,
    module: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct HeaderHint {
    is_module: bool,
    has_prelude: bool,
    imports: Vec<ImportSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum GroupKey {
    Strict(HeaderHint),
    Bundled {
        is_module: bool,
        has_prelude: bool,
        bundled_imports: Vec<ImportSpec>,
        has_unresolved: bool,
        shims: u8,
    },
}

struct Job {
    index: usize,
    path: PathBuf,
    size: u64,
}

pub(crate) fn collect_paths(inputs: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    for input in inputs {
        match fs::metadata(input) {
            Ok(meta) if meta.is_dir() => walk_lean_files(input, &mut files)?,
            _ => files.push(input.clone()),
        }
    }
    files.sort();
    files.dedup();
    Ok(files)
}

fn walk_lean_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|error| format!("cannot read directory {}: {error}", dir.display()))?;
    for entry in entries {
        let entry =
            entry.map_err(|error| format!("reading directory {}: {error}", dir.display()))?;
        let name = entry.file_name();
        let kind = entry
            .file_type()
            .map_err(|error| format!("reading entry {}: {error}", entry.path().display()))?;
        let path = entry.path();
        if kind.is_dir() {
            if !name.to_string_lossy().starts_with('.') {
                walk_lean_files(&path, out)?;
            }
        } else if (kind.is_file() || (kind.is_symlink() && path.is_file()))
            && path.extension().is_some_and(|ext| ext == "lean")
        {
            out.push(path);
        }
    }
    Ok(())
}

pub(crate) fn read_source_file(path: &Path) -> Result<String, String> {
    let file = fs::File::open(path).map_err(|error| format!("cannot read {:?}: {error}", path))?;
    let mut bytes = Vec::new();
    file.take((MAX_SOURCE_BYTES + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|error| format!("reading source: {error}"))?;
    if bytes.len() > MAX_SOURCE_BYTES {
        return Err(format!(
            "unsupported: source exceeds {MAX_SOURCE_BYTES} UTF-8 bytes"
        ));
    }
    String::from_utf8(bytes).map_err(|error| format!("source must be UTF-8: {error}"))
}

pub(crate) fn write_atomic(path: &Path, content: &[u8]) -> std::io::Result<()> {
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let target = if fs::symlink_metadata(path)?.file_type().is_symlink() {
        fs::canonicalize(path)?
    } else {
        path.to_path_buf()
    };
    let perms = fs::metadata(&target)?.permissions();
    let parent = match target.parent() {
        Some(dir) if !dir.as_os_str().is_empty() => dir,
        _ => Path::new("."),
    };
    let pid = std::process::id();
    let (tmp, mut file) = loop {
        let serial = COUNTER.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!(".canolean-{pid}-{serial}.tmp"));
        let mut options = fs::OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        match options.open(&candidate) {
            Ok(file) => break (candidate, file),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error),
        }
    };
    let write_result = (|| -> std::io::Result<()> {
        file.write_all(content)?;
        file.set_permissions(perms)?;
        drop(file);
        fs::rename(&tmp, &target)?;
        Ok(())
    })();
    if write_result.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    write_result
}

fn is_bundled_module(
    libdir: Option<&Path>,
    cache: &mut HashMap<String, bool>,
    module: &str,
) -> bool {
    if let Some(&known) = cache.get(module) {
        return known;
    }
    let bundled = match libdir {
        Some(dir) => {
            let mut path = dir.to_path_buf();
            for segment in module.split('.') {
                path.push(segment);
            }
            path.set_extension("olean");
            path.is_file()
        }
        None => matches!(
            module.split('.').next(),
            Some("Init" | "Std" | "Lean" | "Lake")
        ),
    };
    cache.insert(module.to_owned(), bundled);
    bundled
}

struct HeaderLexer<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> HeaderLexer<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            bytes: text.as_bytes(),
            pos: 0,
        }
    }

    fn skip_trivia(&mut self) -> bool {
        loop {
            while self.pos < self.bytes.len()
                && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\n' | b'\r')
            {
                self.pos += 1;
            }
            if self.bytes[self.pos..].starts_with(b"--") {
                self.pos += 2;
                while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                    self.pos += 1;
                }
                continue;
            }
            if self.bytes[self.pos..].starts_with(b"/-") {
                // Module/declaration doc comments start commands, not header trivia.
                if self.bytes[self.pos..].starts_with(b"/-!")
                    || self.bytes[self.pos..].starts_with(b"/--")
                {
                    return false;
                }
                self.pos += 2;
                let mut depth = 1usize;
                while self.pos < self.bytes.len() && depth > 0 {
                    if self.bytes[self.pos..].starts_with(b"/-") {
                        depth += 1;
                        self.pos += 2;
                    } else if self.bytes[self.pos..].starts_with(b"-/") {
                        depth -= 1;
                        self.pos += 2;
                    } else {
                        self.pos += 1;
                    }
                }
                continue;
            }
            return true;
        }
    }

    fn next_word(&mut self) -> Option<&'a str> {
        if !self.skip_trivia() || self.pos >= self.bytes.len() {
            return None;
        }
        let start = self.pos;
        let mut in_guillemet = false;
        while self.pos < self.bytes.len() {
            let rest = &self.bytes[self.pos..];
            if in_guillemet {
                if rest.starts_with("»".as_bytes()) {
                    self.pos += "»".len();
                    in_guillemet = false;
                } else {
                    self.pos += 1;
                }
                continue;
            }
            if rest.starts_with("«".as_bytes()) {
                in_guillemet = true;
                self.pos += "«".len();
                continue;
            }
            let b = self.bytes[self.pos];
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r')
                || rest.starts_with(b"--")
                || rest.starts_with(b"/-")
            {
                break;
            }
            self.pos += 1;
        }
        if self.pos == start {
            None
        } else {
            std::str::from_utf8(&self.bytes[start..self.pos]).ok()
        }
    }
}

/// Fast, non-authoritative scan of a Lean module header used solely to group
/// files that share a resolved environment onto the same frontend worker.
fn scan_header(text: &str) -> HeaderHint {
    let mut lexer = HeaderLexer::new(text);
    let mut is_module = false;
    let mut has_prelude = false;
    let mut imports = Vec::new();

    let mut current = lexer.next_word();
    if current == Some("module") {
        is_module = true;
        current = lexer.next_word();
    }
    if current == Some("prelude") {
        has_prelude = true;
        current = lexer.next_word();
    }
    while let Some(word) = current {
        let mut visibility = 0u8;
        let mut is_meta = false;
        let mut is_all = false;
        let mut tok = word;
        if tok == "public" {
            visibility = 1;
            let Some(next) = lexer.next_word() else { break };
            tok = next;
        } else if tok == "private" {
            visibility = 2;
            let Some(next) = lexer.next_word() else { break };
            tok = next;
        }
        if tok == "meta" {
            is_meta = true;
            let Some(next) = lexer.next_word() else { break };
            tok = next;
        }
        if tok != "import" {
            break;
        }
        let Some(mut module_tok) = lexer.next_word() else {
            break;
        };
        if module_tok == "all" {
            is_all = true;
            let Some(next) = lexer.next_word() else { break };
            module_tok = next;
        }
        imports.push(ImportSpec {
            visibility,
            is_meta,
            is_all,
            module: module_tok.to_owned(),
        });
        current = lexer.next_word();
    }

    HeaderHint {
        is_module,
        has_prelude,
        imports,
    }
}

fn group_key(
    hint: HeaderHint,
    bundled_only: bool,
    libdir: Option<&Path>,
    bundled_cache: &mut HashMap<String, bool>,
) -> GroupKey {
    if !bundled_only {
        return GroupKey::Strict(hint);
    }
    let mut bundled_imports = Vec::new();
    let mut shims = 0u8;
    for imp in &hint.imports {
        // Mirrors `bundledShims` in `bridge/Frontend.lean`.
        match imp.module.as_str() {
            "Mathlib.Logic.Equiv.Defs" => shims |= 1,
            "Mathlib.Data.Finset.Max" => shims |= 2,
            "Mathlib.Tactic.CongrExclamation" => shims |= 4,
            _ => {}
        }
        if is_bundled_module(libdir, bundled_cache, &imp.module) {
            bundled_imports.push(imp.clone());
        }
    }
    let has_unresolved = bundled_imports.len() < hint.imports.len();
    GroupKey::Bundled {
        is_module: hint.is_module,
        has_prelude: hint.has_prelude,
        bundled_imports,
        has_unresolved,
        shims,
    }
}

fn peek_header(path: &Path) -> Result<(u64, String), String> {
    let file = fs::File::open(path).map_err(|error| format!("cannot read {:?}: {error}", path))?;
    let size = file
        .metadata()
        .map_err(|error| format!("cannot read {:?}: {error}", path))?
        .len();
    if size > MAX_SOURCE_BYTES as u64 {
        return Err(format!(
            "unsupported: source exceeds {MAX_SOURCE_BYTES} UTF-8 bytes"
        ));
    }
    let mut bytes = Vec::with_capacity((size as usize).min(HEADER_PEEK_BYTES));
    file.take(HEADER_PEEK_BYTES as u64)
        .read_to_end(&mut bytes)
        .map_err(|error| format!("reading source: {error}"))?;
    let text = match String::from_utf8(bytes) {
        Ok(text) => text,
        Err(error) => {
            let valid_up_to = error.utf8_error().valid_up_to();
            let bytes = error.into_bytes();
            // Truncation at HEADER_PEEK_BYTES may split a multi-byte scalar.
            if valid_up_to > 0 && bytes.len() == HEADER_PEEK_BYTES && bytes.len() - valid_up_to < 4
            {
                String::from_utf8(bytes[..valid_up_to].to_vec()).unwrap_or_default()
            } else {
                return Err(format!(
                    "source must be UTF-8: invalid byte at {valid_up_to}"
                ));
            }
        }
    };
    Ok((size, text))
}

fn process_file(formatter: &mut Formatter, path: &Path, mode: BatchMode) -> (FileOutcome, bool) {
    let source = match read_source_file(path) {
        Ok(source) => source,
        Err(error) => return (FileOutcome::Error(error), false),
    };
    let output = match formatter.format(&source) {
        Ok(output) => output,
        Err(error) => {
            let fatal_frontend = error.kind == ErrorKind::Frontend;
            return (FileOutcome::Error(error.to_string()), fatal_frontend);
        }
    };
    if output == source {
        return (FileOutcome::Unchanged, false);
    }
    match mode {
        BatchMode::Check => (FileOutcome::Changed, false),
        BatchMode::InPlace => match write_atomic(path, output.as_bytes()) {
            Ok(()) => (FileOutcome::Changed, false),
            Err(error) => (
                FileOutcome::Error(format!("writing {:?}: {error}", path)),
                false,
            ),
        },
    }
}

fn open_formatter(
    bundled_only: bool,
    search_paths: &[PathBuf],
    extensions: &Extensions,
) -> canolean::Result<Formatter> {
    let formatter = if search_paths.is_empty() {
        Formatter::with_context(bundled_only)?
    } else {
        Formatter::with_search_path(search_paths)?
    };
    Ok(if extensions.is_empty() {
        formatter
    } else {
        formatter.with_extensions(extensions.clone())
    })
}

pub(crate) fn run_batch(
    files: &[PathBuf],
    mode: BatchMode,
    bundled_only: bool,
    search_paths: &[PathBuf],
    extensions: &Extensions,
    jobs: usize,
) -> Vec<FileReport> {
    let jobs = jobs.max(1);
    let mut outcomes: Vec<Option<FileOutcome>> = (0..files.len()).map(|_| None).collect();
    let libdir = bundled_only.then(canolean::bundled_libdir).flatten();
    let mut bundled_cache = HashMap::new();
    let mut groups_map: HashMap<GroupKey, Vec<Job>> = HashMap::new();

    for (index, path) in files.iter().enumerate() {
        match peek_header(path) {
            Ok((size, prefix)) => {
                let key = group_key(
                    scan_header(&prefix),
                    bundled_only,
                    libdir.as_deref(),
                    &mut bundled_cache,
                );
                groups_map.entry(key).or_default().push(Job {
                    index,
                    path: path.clone(),
                    size,
                });
            }
            Err(error) => {
                outcomes[index] = Some(FileOutcome::Error(error));
            }
        }
    }

    let mut groups: Vec<(u64, Vec<Job>)> = groups_map
        .into_values()
        .map(|mut group| {
            // Schedule largest files first within each environment group.
            group.sort_by(|a, b| b.size.cmp(&a.size).then_with(|| a.index.cmp(&b.index)));
            let weight: u64 = group.iter().map(|job| FILE_BASE_WEIGHT + job.size).sum();
            (weight, group)
        })
        .collect();
    groups.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1[0].index.cmp(&b.1[0].index)));

    let slot_counts: Vec<usize> = groups
        .iter()
        .map(|(weight, group)| {
            if jobs <= 1 || group.len() <= 1 {
                1
            } else {
                ((*weight / WORKER_STARTUP_WEIGHT) as usize)
                    .max(1)
                    .min(jobs)
                    .min(group.len())
            }
        })
        .collect();

    // Give every group an initial worker slot before adding parallel slots to
    // large groups, so no group waits behind smaller ones and the largest file
    // starts immediately.
    let mut tasks = VecDeque::new();
    for group_idx in 0..groups.len() {
        tasks.push_back(group_idx);
    }
    let max_slots = slot_counts.iter().copied().max().unwrap_or(0);
    for round in 1..max_slots {
        for (group_idx, &slots) in slot_counts.iter().enumerate() {
            if round < slots {
                tasks.push_back(group_idx);
            }
        }
    }

    let worker_count = jobs.min(tasks.len());
    if worker_count > 0 {
        let task_queue = Mutex::new(tasks);
        let group_queues: Vec<Mutex<VecDeque<Job>>> = groups
            .into_iter()
            .map(|(_, group)| Mutex::new(VecDeque::from(group)))
            .collect();
        let results = Mutex::new(outcomes);

        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                scope.spawn(|| {
                    loop {
                        let Some(group_idx) = task_queue.lock().unwrap().pop_front() else {
                            break;
                        };
                        let Some(first_job) = group_queues[group_idx].lock().unwrap().pop_front()
                        else {
                            continue;
                        };
                        let mut formatter =
                            match open_formatter(bundled_only, search_paths, extensions) {
                                Ok(formatter) => Some(formatter),
                                Err(error) => {
                                    let message = error.to_string();
                                    let mut out = results.lock().unwrap();
                                    out[first_job.index] =
                                        Some(FileOutcome::Error(message.clone()));
                                    let mut q = group_queues[group_idx].lock().unwrap();
                                    while let Some(job) = q.pop_front() {
                                        out[job.index] = Some(FileOutcome::Error(message.clone()));
                                    }
                                    continue;
                                }
                            };

                        let mut next_job = Some(first_job);
                        while let Some(job) = next_job {
                            if formatter.is_none() {
                                match open_formatter(bundled_only, search_paths, extensions) {
                                    Ok(fresh) => formatter = Some(fresh),
                                    Err(error) => {
                                        results.lock().unwrap()[job.index] =
                                            Some(FileOutcome::Error(error.to_string()));
                                        next_job =
                                            group_queues[group_idx].lock().unwrap().pop_front();
                                        continue;
                                    }
                                }
                            }
                            let (outcome, fatal_frontend) =
                                process_file(formatter.as_mut().unwrap(), &job.path, mode);
                            results.lock().unwrap()[job.index] = Some(outcome);
                            if fatal_frontend {
                                // Drop the broken frontend; a fresh one will start if needed.
                                formatter = None;
                            }
                            next_job = group_queues[group_idx].lock().unwrap().pop_front();
                        }

                        // Exit the frontend between groups so the OS reclaims its
                        // imported .olean memory.
                        if let Some(formatter) = formatter {
                            let _ = formatter.finish();
                        }
                    }
                });
            }
        });
        outcomes = results.into_inner().unwrap();
    }

    files
        .iter()
        .zip(outcomes)
        .map(|(path, outcome)| FileReport {
            path: path.clone(),
            outcome: outcome.unwrap_or_else(|| {
                FileOutcome::Error("internal: file was not processed".to_owned())
            }),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scan_header_extracts_module_prelude_and_imports_across_comments() {
        let source = "\
-- leading line comment
/- nested /- block -/ comment -/
module
public import Init.Control.State
import all CCF.Foo
meta import CCF.Bar
/-! module doc ends header -/
import ShouldNotBeSeen
";
        let hint = scan_header(source);
        assert!(hint.is_module);
        assert!(!hint.has_prelude);
        assert_eq!(hint.imports.len(), 3);
        assert_eq!(hint.imports[0].module, "Init.Control.State");
        assert_eq!(hint.imports[0].visibility, 1);
        assert_eq!(hint.imports[1].module, "CCF.Foo");
        assert!(hint.imports[1].is_all);
        assert_eq!(hint.imports[2].module, "CCF.Bar");
        assert!(hint.imports[2].is_meta);
    }

    #[test]
    fn bundled_group_keys_merge_distinct_local_imports() {
        let mut cache = HashMap::new();
        let a = group_key(
            scan_header("module\npublic import CCF.Alpha\n"),
            true,
            None,
            &mut cache,
        );
        let b = group_key(
            scan_header("module\npublic import CCF.Beta\npublic import CCF.Gamma\n"),
            true,
            None,
            &mut cache,
        );
        let c = group_key(
            scan_header(
                "module\npublic import CCF.Alpha\npublic import Mathlib.Logic.Equiv.Defs\n",
            ),
            true,
            None,
            &mut cache,
        );
        assert_eq!(a, b);
        assert_ne!(a, c);
    }

    #[test]
    fn write_atomic_preserves_permissions_and_avoids_existing_temp_collisions() {
        let dir = std::env::temp_dir().join(format!("canolean-atomic-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let target = dir.join("Target.lean");
        fs::write(&target, b"def old := 0\n").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&target, fs::Permissions::from_mode(0o640)).unwrap();
        }
        // Pre-populate a colliding temp file to verify create_new skips past it.
        let collider = dir.join(format!(".canolean-{}-0.tmp", std::process::id()));
        fs::write(&collider, b"untouched").unwrap();

        write_atomic(&target, b"def updated := 1\n").unwrap();
        assert_eq!(fs::read(&target).unwrap(), b"def updated := 1\n");
        assert_eq!(fs::read(&collider).unwrap(), b"untouched");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                fs::metadata(&target).unwrap().permissions().mode() & 0o777,
                0o640
            );
        }
        let _ = fs::remove_dir_all(&dir);
    }
}
