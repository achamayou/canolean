use std::io::Write;
use std::process::{Command, Output, Stdio};

fn run(source: &[u8], args: &[&str]) -> Output {
    feed(
        Command::new(env!("CARGO_BIN_EXE_canolean")).args(args),
        source,
    )
}

fn feed(command: &mut Command, source: &[u8]) -> Output {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if let Err(error) = child.stdin.take().unwrap().write_all(source) {
        // Argument errors can exit before the child reads stdin.
        assert_eq!(error.kind(), std::io::ErrorKind::BrokenPipe);
    }
    child.wait_with_output().unwrap()
}

/// Lean's libraries are those of the toolchain the tool was built with. It
/// once ran the `lean` on `PATH` to ask where they are: with none there it
/// failed, and with elan the answer depended on the directory.
#[test]
fn the_toolchain_is_not_looked_up_on_the_path() {
    let mut command = Command::new(env!("CARGO_BIN_EXE_canolean"));
    command
        .env("PATH", "/nonexistent")
        .env_remove("LEAN_SYSROOT");
    let output = feed(&mut command, b"def  x:=1");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"def x := 1\n");
}

#[test]
fn cli_emits_only_certified_source() {
    let output = run(b"def  x:=1", &[]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"def x := 1\n");
    assert!(output.stderr.is_empty());
}

#[test]
fn documentation_preserves_internal_whitespace() {
    let source = b"/-!\n  Module docs.  \n  -/\n/--   -/\ndef  x:=1\n";
    let expected = b"/-!\n  Module docs.  \n  -/\n\n/--   -/\ndef x := 1\n";
    let output = run(source, &[]);
    assert!(output.status.success(), "{:?}", output.stderr);
    assert_eq!(output.stdout, expected);
}

#[test]
fn unresolved_imports_require_bundled_only_mode() {
    let source = b"import CanoleanFixture.Missing\n\ndef  x:=1\n";
    let strict = run(source, &[]);
    assert_eq!(strict.status.code(), Some(2));
    assert!(strict.stdout.is_empty());
    assert!(String::from_utf8_lossy(&strict.stderr).contains("CanoleanFixture"));

    let bundled = run(source, &["--bundled-only"]);
    assert!(bundled.status.success(), "{:?}", bundled.stderr);
    assert_eq!(
        bundled.stdout,
        b"import CanoleanFixture.Missing\n\ndef x := 1\n"
    );
    assert!(
        String::from_utf8_lossy(&bundled.stderr).contains("unresolved imports were not loaded")
    );
}

#[test]
fn lean_436_preserves_ccf_style_module_headers_without_loading_project_imports() {
    let args = ["--bundled-only"];
    let source = b"module\npublic  import Init\npublic import CanoleanFixture.Missing\nimport all CanoleanFixture.Other\n@[ expose ] public section\ndef  x:=1\n";
    let expected = b"module\npublic import Init\npublic import CanoleanFixture.Missing\nimport all CanoleanFixture.Other\n\n@[expose] public section\n\ndef x := 1\n";
    let output = run(source, &args);
    assert!(output.status.success(), "{:?}", output.stderr);
    assert_eq!(output.stdout, expected);
    let second = run(&output.stdout, &args);
    assert!(second.status.success(), "{:?}", second.stderr);
    assert_eq!(output.stdout, second.stdout);

    let inert = run(
        b"import CanoleanFixture.Missing\nopen CanoleanFixture\nopen CanoleanFixture (demo)\nset_option autoImplicit false\ninitialize scenario \"demo\" do\n  pure ()\n#eval IO.println \"must not run\"\nopen CanoleanFixture in\nrun_cmd IO.println \"must not run\"\n",
        &args,
    );
    assert!(
        inert.status.success(),
        "{}",
        String::from_utf8_lossy(&inert.stderr)
    );
    let text = String::from_utf8(inert.stdout).unwrap();
    assert!(text.contains("open CanoleanFixture\n"));
    assert!(text.contains("open CanoleanFixture (demo)\n"));
    assert!(text.contains("set_option autoImplicit false\n"));
    assert!(text.contains("initialize"));
    assert!(text.contains("#eval IO.println \"must not run\"\n"));
    assert!(text.contains("open CanoleanFixture in\nrun_cmd\n  IO.println \"must not run\"\n"));
    let second = run(text.as_bytes(), &args);
    assert!(second.status.success());
    assert_eq!(second.stdout, text.as_bytes());

    // An option holds for the commands that follow, and after `in` for one.
    let options = run(
        b"set_option  maxRecDepth 2048\nset_option trace.Meta.debug \"x\" in\n/-- A doc. -/\ndef  y:=1\n",
        &args,
    );
    assert!(
        options.status.success(),
        "{}",
        String::from_utf8_lossy(&options.stderr)
    );
    assert_eq!(
        String::from_utf8(options.stdout).unwrap(),
        "set_option maxRecDepth 2048\n\nset_option trace.Meta.debug \"x\" in\n/-- A doc. -/\ndef y := 1\n"
    );
    // With `doc.verso`, Lean reads a documentation comment as markup,
    // relative to the column it opens at. Such a comment is not laid out.
    for source in [
        &b"set_option doc.verso true\n/-- A *doc*. -/\ndef x := 1\n"[..],
        b"set_option doc.verso true in\n/-- A *doc*. -/\ndef x := 1\n",
    ] {
        let verso = run(source, &args);
        assert_eq!(
            verso.status.code(),
            Some(2),
            "{}",
            String::from_utf8_lossy(&verso.stderr)
        );
        assert!(verso.stdout.is_empty());
    }
    // The option ends with the section it is set in.
    let scoped = run(
        b"section\nset_option doc.verso true\nend\n/-- A *doc*. -/\ndef x := 1\n",
        &args,
    );
    assert!(
        scoped.status.success(),
        "{}",
        String::from_utf8_lossy(&scoped.stderr)
    );
}

#[test]
fn ccf_notation_preserves_interpolation_and_ascii_operators() {
    let source =
        b"def fmt (n:Nat) := s!\"v={n+1}\"\ndef bounded : {n : Nat // n<=1} := boundedValue\n";
    let expected = b"def fmt (n : Nat) := s!\"v={n + 1}\"\n\ndef bounded : {n : Nat // n <= 1} := boundedValue\n";
    let output = run(source, &[]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, expected);
}

#[test]
fn ccf_ambiguous_terms_and_documented_constructors_round_trip() {
    let source = b"inductive Example where\n  /-- This is kept. -/\n  | mk\n\ndef g := f\n  {value}\n\ndef h : Option Nat := do\n  let some x <- getValue\n    | none\n  let some y := otherValue\n    | none\n  pure (x+y)\n";
    let output = run(source, &[]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("  /-- This is kept. -/\n  | mk\n"));
    assert!(text.contains("def g := f { value }\n"));
    let repeated = run(text.as_bytes(), &[]);
    assert_eq!(repeated.stdout, text.as_bytes());
    assert!(repeated.status.success());
}

#[test]
fn ccf_record_puns_use_one_space_inside_inline_braces() {
    let expected = b"def push := records.push { file, line, value }\n\ndef set := {1, 2}\n\ndef record := {field := value}\n";
    for source in [
        b"def push := records.push {file,line,value}\ndef set := { 1, 2 }\ndef record := { field := value }\n".as_slice(),
        expected.as_slice(),
    ] {
        let output = run(source, &[]);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        assert_eq!(output.stdout, expected);
    }
}

#[test]
fn ccf_record_and_let_wrap_without_changing_the_parse() {
    let name = "longName".repeat(12);
    let source = format!(
        "def f :=\n  let value := calculate {name}\n  build {{value with\n    first := value\n    second := {name}}}\n"
    );
    let first = run(source.as_bytes(), &[]);
    assert!(
        first.status.success(),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    let text = String::from_utf8(first.stdout).unwrap();
    assert!(text.contains("\n  build {value with\n    first := value\n    second := "));
    let second = run(text.as_bytes(), &[]);
    assert!(second.status.success());
    assert_eq!(text.as_bytes(), second.stdout);
}

#[test]
fn a_long_let_body_wraps_without_changing_the_parse() {
    let argument = "x".repeat(96);
    let input = format!("def f := let (x, y) := g {argument}; f x y\n");
    let expected = format!("def f :=\n  let (x, y) := g\n    {argument};\n    f x y\n");
    for source in [input, expected.clone()] {
        let output = run(source.as_bytes(), &[]);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, expected.as_bytes());
    }
}

#[test]
fn ccf_notation_works_without_loading_mathlib_or_local_modules() {
    let source = "module\npublic import Example.Missing\npublic import Mathlib.Logic.Equiv.Defs\npublic import Mathlib.Data.Finset.Max\npublic import Mathlib.Tactic.CongrExclamation\n\ndef f : A≃B := by congr!\ndef g := f ⊤ (↑)\ndef j := json% {answer:$value}\n";
    let args = ["--bundled-only"];
    let output = run(source.as_bytes(), &args);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("def f : A ≃ B := by\n  congr!\n"));
    assert!(text.contains("def g := f ⊤ (↑)\n"));
    assert!(text.contains("def j := json% {answer: $value}\n"));
    let second = run(text.as_bytes(), &args);
    assert!(second.status.success());
    assert_eq!(text.as_bytes(), second.stdout);

    let unsupported = run(b"macro \"project_form\" : term => `(1)\n", &args);
    assert_eq!(unsupported.status.code(), Some(2));
    assert!(unsupported.stdout.is_empty());
}

#[test]
fn crlf_input_canonicalises_to_lf() {
    let source = b"/-- doc\r\nline -/\r\ndef  x:=1 -- tail\r\n";
    let expected = b"/-- doc\nline -/\ndef x := 1 -- tail\n";
    let output = run(source, &[]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, expected);
}

#[test]
fn failures_emit_diagnostics_but_no_source() {
    for (source, args, expected) in [
        (
            b"def x := 1".as_slice(),
            vec!["--max-candidates", "1"],
            "unknown option --max-candidates",
        ),
        (b"def x := (".as_slice(), vec![], "parse:"),
        (
            b"macro \"magic\" : term => `(1)\ndef x := magic".as_slice(),
            vec![],
            "unsupported:",
        ),
        (b"\xff".as_slice(), vec![], "UTF-8"),
        (b"def x := 1\r".as_slice(), vec![], "parse:"),
        (b"#eval 1".as_slice(), vec![], "unsupported:"),
    ] {
        let output = run(source, &args);
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(expected),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

fn temp_dir(label: &str) -> std::path::PathBuf {
    use std::sync::atomic::{AtomicU64, Ordering};
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "canolean-cli-{label}-{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn check_mode_handles_stdin_files_and_directories() {
    let clean = run(b"def x := 1\n", &["--check"]);
    assert_eq!(clean.status.code(), Some(0));
    assert!(clean.stdout.is_empty());

    let dirty = run(b"def  x:=1\n", &["--check"]);
    assert_eq!(dirty.status.code(), Some(1));
    assert_eq!(String::from_utf8(dirty.stdout).unwrap(), "<stdin>\n");

    let dir = temp_dir("check");
    std::fs::create_dir_all(dir.join("sub")).unwrap();
    std::fs::create_dir_all(dir.join(".lake")).unwrap();
    let a = dir.join("A.lean");
    let b = dir.join("sub").join("B.lean");
    let ignored = dir.join(".lake").join("Ignored.lean");
    std::fs::write(&a, "def a := 1\n").unwrap();
    std::fs::write(&b, "def  b:=2\n").unwrap();
    // Hidden directories (like .lake) must be skipped, even if invalid Lean.
    std::fs::write(&ignored, "def broken := (\n").unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_canolean"))
        .args(["--check", "--jobs", "2"])
        .arg(&dir)
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(1),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        format!("{}\n", b.display())
    );

    // A parse error takes precedence over unformatted files (exit code 2).
    let broken = dir.join("C.lean");
    std::fs::write(&broken, "def broken := (\n").unwrap();
    let err_out = Command::new(env!("CARGO_BIN_EXE_canolean"))
        .args(["--check", "-j2"])
        .arg(&dir)
        .output()
        .unwrap();
    assert_eq!(err_out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&err_out.stderr).contains("C.lean"));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn in_place_formats_multiple_files_and_reuses_bundled_environments() {
    let dir = temp_dir("inplace");
    let a = dir.join("A.lean");
    let b = dir.join("B.lean");
    let c = dir.join("C.lean");
    let d = dir.join("D.lean");
    std::fs::write(&a, "module\npublic import Local.One\n\ndef  a:=1\n").unwrap();
    std::fs::write(
        &b,
        "module\npublic import Local.Two\npublic import Local.Three\n\ndef b := 2\n",
    )
    .unwrap();
    std::fs::write(
        &c,
        "module\npublic import Local.Four\npublic import Mathlib.Logic.Equiv.Defs\n\ndef f : A≃B := x\n",
    )
    .unwrap();
    std::fs::write(&d, "module\npublic import Local.Five\n\ndef  d:=4\n").unwrap();

    let before_mtime = std::fs::metadata(&b).unwrap().modified().unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_canolean"))
        .args(["--in-place", "--bundled-only", "--jobs=2"])
        .arg(&dir)
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        std::fs::read_to_string(&a).unwrap(),
        "module\npublic import Local.One\n\ndef a := 1\n"
    );
    assert_eq!(
        std::fs::read_to_string(&b).unwrap(),
        "module\npublic import Local.Two\npublic import Local.Three\n\ndef b := 2\n"
    );
    assert_eq!(
        std::fs::metadata(&b).unwrap().modified().unwrap(),
        before_mtime
    );
    assert_eq!(
        std::fs::read_to_string(&c).unwrap(),
        "module\npublic import Local.Four\npublic import Mathlib.Logic.Equiv.Defs\n\ndef f : A ≃ B := x\n"
    );
    assert_eq!(
        std::fs::read_to_string(&d).unwrap(),
        "module\npublic import Local.Five\n\ndef d := 4\n"
    );

    let check = Command::new(env!("CARGO_BIN_EXE_canolean"))
        .args(["--check", "--bundled-only", "-j2"])
        .arg(&dir)
        .output()
        .unwrap();
    assert_eq!(
        check.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(check.stdout.is_empty());

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn cli_rejects_invalid_option_combinations() {
    let dir = temp_dir("invalid");
    let a = dir.join("A.lean");
    let b = dir.join("B.lean");
    std::fs::write(&a, "def a := 1\n").unwrap();
    std::fs::write(&b, "def b := 2\n").unwrap();

    for (args, expected) in [
        (vec!["--check", "--in-place"], "cannot be combined"),
        (vec!["--in-place"], "requires at least one"),
        (vec!["--in-place", "-"], "requires at least one"),
        (vec!["--jobs", "0"], "invalid value for --jobs"),
        (vec!["--jobs=abc"], "invalid value for --jobs"),
        (vec!["--bundled-only", "--lake"], "cannot be combined"),
        (
            vec!["--bundled-only", "--lean-path", "/tmp"],
            "cannot be combined",
        ),
    ] {
        let output = run(b"def x := 1\n", &args);
        assert_eq!(output.status.code(), Some(2));
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(expected),
            "args={args:?} stderr={}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    let multi_stdout = Command::new(env!("CARGO_BIN_EXE_canolean"))
        .arg(&a)
        .arg(&b)
        .output()
        .unwrap();
    assert_eq!(multi_stdout.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&multi_stdout.stderr).contains("require --check or --in-place")
    );

    let dir_stdout = Command::new(env!("CARGO_BIN_EXE_canolean"))
        .arg(&dir)
        .output()
        .unwrap();
    assert_eq!(dir_stdout.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&dir_stdout.stderr).contains("require --check or --in-place"));

    let version = Command::new(env!("CARGO_BIN_EXE_canolean"))
        .arg("--version")
        .output()
        .unwrap();
    assert!(version.status.success());
    assert!(String::from_utf8_lossy(&version.stdout).starts_with("canolean "));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn relocated_binary_prefers_sibling_frontend_and_runs_standalone() {
    let dir = temp_dir("relocated");
    let copied_bin = dir.join(if cfg!(windows) {
        "canolean.exe"
    } else {
        "canolean"
    });
    std::fs::copy(env!("CARGO_BIN_EXE_canolean"), &copied_bin).unwrap();

    // Runs standalone from another directory without CANOLEAN_FRONTEND set.
    let mut cmd = Command::new(&copied_bin);
    cmd.env_remove("CANOLEAN_FRONTEND");
    let output = feed(&mut cmd, b"def  x:=1\n");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"def x := 1\n");

    // A sibling `canolean-frontend` next to the binary takes precedence over
    // build-time OUT_DIR and embedded extraction.
    let sibling = dir.join(if cfg!(windows) {
        "canolean-frontend.exe"
    } else {
        "canolean-frontend"
    });
    std::fs::write(&sibling, b"not-a-valid-frontend").unwrap();
    let mut cmd = Command::new(&copied_bin);
    cmd.env_remove("CANOLEAN_FRONTEND");
    let sibling_out = feed(&mut cmd, b"def x := 1\n");
    assert_eq!(sibling_out.status.code(), Some(2));
    assert!(sibling_out.stdout.is_empty());

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn lean_path_loads_project_imports_and_extracts_custom_syntax_on_demand() {
    let dir = temp_dir("lean-path");
    let lib_src = dir.join("CustomSyntax.lean");
    let lib_olean = dir.join("CustomSyntax.olean");
    std::fs::write(
        &lib_src,
        "def addPair (a b : Nat) : Nat := a + b\n\
         infixl:65 \" ⊕ \" => addPair\n\
         syntax \"⟪\" term \"⟫\" : term\n\
         macro_rules | `(⟪$x⟫) => `($x)\n\
         namespace ScopedOps\n\
         scoped infixl:70 \" ⊗ \" => Nat.mul\n\
         end ScopedOps\n",
    )
    .unwrap();

    let lean_bin = std::path::Path::new(env!("CANOLEAN_LEAN_SYSROOT"))
        .join("bin")
        .join(if cfg!(windows) { "lean.exe" } else { "lean" });
    let compiled = Command::new(&lean_bin)
        .arg("-R")
        .arg(&dir)
        .args(["-o"])
        .arg(&lib_olean)
        .arg(&lib_src)
        .output()
        .unwrap();
    assert!(
        compiled.status.success(),
        "lean -o failed: {}",
        String::from_utf8_lossy(&compiled.stderr)
    );

    let input = "import CustomSyntax\n\ndef  f (a b:Nat):=⟪ a⊕b ⟫\n\nopen ScopedOps in\ndef  g (a b:Nat):=a⊗b\n";
    let expected = "import CustomSyntax\n\ndef f (a b : Nat) := ⟪ a ⊕ b ⟫\n\nopen ScopedOps in\ndef g (a b : Nat) := a ⊗ b\n";

    // Without --lean-path, the project import is rejected.
    let without = run(input.as_bytes(), &[]);
    assert_eq!(without.status.code(), Some(2));
    assert!(without.stdout.is_empty());

    // With --lean-path, the project module is loaded and its custom global and
    // scoped syntax is extracted on demand, certified, and formatted.
    let path_arg = dir.to_str().unwrap();
    let formatted = run(input.as_bytes(), &["--lean-path", path_arg]);
    assert!(
        formatted.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&formatted.stderr)
    );
    assert_eq!(
        String::from_utf8(formatted.stdout.clone()).unwrap(),
        expected
    );

    let second = run(&formatted.stdout, &["--lean-path", path_arg]);
    assert!(
        second.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&second.stderr)
    );
    assert_eq!(second.stdout, formatted.stdout);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn cli_ext_verso_flag_and_public_extension_api() {
    let source = concat!(
        "set_option doc.verso true\n\n",
        "/--\nA *Verso* doc.\n-/\n",
        "def  answer:=42\n",
    );

    // Default CLI without --ext verso still refuses Verso docs.
    let without = run(source.as_bytes(), &["--bundled-only"]);
    assert_eq!(without.status.code(), Some(2));
    assert!(without.stdout.is_empty());

    // With --ext verso, the file formats canonically and is idempotent.
    let with_verso = run(source.as_bytes(), &["--bundled-only", "--ext", "verso"]);
    assert!(
        with_verso.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&with_verso.stderr)
    );
    let text = String::from_utf8(with_verso.stdout).unwrap();
    assert!(
        text.contains("/--\nA *Verso* doc.\n-/\ndef answer := 42\n"),
        "{text}"
    );

    let second = run(text.as_bytes(), &["--bundled-only", "--ext=verso"]);
    assert!(second.status.success());
    assert_eq!(second.stdout, text.as_bytes());

    // Unknown extension names are rejected.
    let bogus = run(b"def x := 1\n", &["--ext", "nonexistent"]);
    assert_eq!(bogus.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&bogus.stderr).contains("unknown extension"),
        "{}",
        String::from_utf8_lossy(&bogus.stderr)
    );

    // Custom Extension implementations can plug in via the public `canolean::ext` API.
    struct CustomVerso;
    impl canolean::ext::Extension for CustomVerso {
        fn name(&self) -> &'static str {
            "custom-verso"
        }

        fn opaque_token(&self, node: canolean::ext::NodeView<'_>) -> Option<&'static str> {
            canolean::ext::VersoExtension::new().opaque_token(node)
        }

        fn format_opaque(
            &self,
            node: canolean::ext::NodeView<'_>,
            text: &str,
            source_col: usize,
            target_col: Option<usize>,
            ctx: &mut canolean::ext::ExtensionContext<'_>,
        ) -> canolean::Result<Option<canolean::ext::OpaqueFormat>> {
            canolean::ext::VersoExtension::new()
                .format_opaque(node, text, source_col, target_col, ctx)
        }

        fn verify_opaque(
            &self,
            node: canolean::ext::NodeView<'_>,
            text: &str,
            pinned_col: Option<usize>,
        ) -> canolean::Result<()> {
            canolean::ext::VersoExtension::new().verify_opaque(node, text, pinned_col)
        }

        fn handles_documentation(
            &self,
            node: canolean::ext::NodeView<'_>,
            kind: &str,
            opener: &str,
        ) -> bool {
            canolean::ext::VersoExtension::new().handles_documentation(node, kind, opener)
        }
    }

    let mut formatter = canolean::Formatter::with_context(true)
        .unwrap()
        .with_extensions(canolean::ext::Extensions::new().with(CustomVerso));
    assert_eq!(formatter.format(source).unwrap(), text);
    formatter.finish().unwrap();
}
