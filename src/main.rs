mod batch;

use batch::{BatchMode, FileOutcome, collect_paths, read_source_file, run_batch};
use canolean::ext::Extensions;
use canolean::{Formatter, MAX_SOURCE_BYTES};
use std::io::{self, Read, Write};
use std::path::PathBuf;
use std::process::ExitCode;

enum Mode {
    Stdout,
    Check,
    InPlace,
}

struct Cli {
    mode: Mode,
    bundled_only: bool,
    use_lake: bool,
    lean_paths: Vec<PathBuf>,
    extensions: Extensions,
    jobs: usize,
    paths: Vec<PathBuf>,
    show_help: bool,
    show_version: bool,
}

const USAGE: &str = "\
Usage: canolean [OPTIONS] [PATH...]
Read Lean file(s) or stdin and format to canonical source.
The layout is checked against Lean's grammar rules, not by parsing it again.
Requires Lean 4.36.0.

Options:
  -i, --in-place       Format files in place (writes only changed files)
      --check          Check if inputs are already formatted (exit 1 if not)
  -j, --jobs N         Number of parallel workers (default: available CPUs)
      --bundled-only   Preserve unresolved imports without loading them
      --lean-path PATH Add project .olean search path(s) (extracts syntax on demand)
      --lake           Load project .olean search paths via `lake env printenv LEAN_PATH`
      --ext NAME       Enable a built-in driver extension (available: verso)
  -V, --version        Print version and exit
  -h, --help           Print this help and exit

Paths may be files, directories (searched recursively for *.lean, skipping
hidden directories), or '-' for stdin. With no mode flag, a single file or
stdin is written to stdout.

Exit status: 0 = ok, 1 = needs formatting (--check), 2 = error.";

fn default_jobs() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

fn parse_jobs(value: &str) -> Result<usize, String> {
    value
        .parse::<usize>()
        .ok()
        .filter(|&n| n > 0)
        .ok_or_else(|| format!("invalid value for --jobs: {value:?} (expected positive integer)"))
}

fn parse_args() -> Result<Cli, String> {
    let mut mode = Mode::Stdout;
    let mut check = false;
    let mut in_place = false;
    let mut bundled_only = false;
    let mut use_lake = false;
    let mut lean_paths = Vec::new();
    let mut extensions = Extensions::new();
    let mut jobs = None;
    let mut paths = Vec::new();
    let mut positional = false;
    let mut show_help = false;
    let mut show_version = false;

    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        if positional {
            paths.push(PathBuf::from(arg));
            continue;
        }
        match arg.as_str() {
            "--help" | "-h" => show_help = true,
            "--version" | "-V" => show_version = true,
            "--bundled-only" => bundled_only = true,
            "--lake" => use_lake = true,
            "--ext" => {
                let value = args
                    .next()
                    .ok_or_else(|| "--ext requires an extension name".to_owned())?;
                let ext = Extensions::builtin(&value)
                    .ok_or_else(|| format!("unknown extension {value:?} (available: verso)"))?;
                extensions.push(ext);
            }
            "--lean-path" => {
                let value = args
                    .next()
                    .ok_or_else(|| "--lean-path requires a path".to_owned())?;
                for entry in std::env::split_paths(&value) {
                    if !entry.as_os_str().is_empty() {
                        lean_paths.push(entry);
                    }
                }
            }
            "--check" => check = true,
            "--in-place" | "-i" => in_place = true,
            "--jobs" | "-j" => {
                let value = args
                    .next()
                    .ok_or_else(|| format!("{arg} requires a positive integer"))?;
                jobs = Some(parse_jobs(&value)?);
            }
            "--" => positional = true,
            _ if arg.starts_with("--ext=") => {
                let value = &arg["--ext=".len()..];
                let ext = Extensions::builtin(value)
                    .ok_or_else(|| format!("unknown extension {value:?} (available: verso)"))?;
                extensions.push(ext);
            }
            _ if arg.starts_with("--lean-path=") => {
                let value = &arg["--lean-path=".len()..];
                for entry in std::env::split_paths(value) {
                    if !entry.as_os_str().is_empty() {
                        lean_paths.push(entry);
                    }
                }
            }
            _ if arg.starts_with("--jobs=") => {
                jobs = Some(parse_jobs(&arg["--jobs=".len()..])?);
            }
            _ if arg.starts_with("-j") && arg.len() > 2 => {
                jobs = Some(parse_jobs(&arg[2..])?);
            }
            flag if flag.starts_with('-') && flag != "-" => {
                return Err(format!("unknown option {flag}"));
            }
            _ => paths.push(PathBuf::from(arg)),
        }
    }

    if check && in_place {
        return Err("--check and --in-place cannot be combined".to_owned());
    }
    if bundled_only && (use_lake || !lean_paths.is_empty()) {
        return Err("--bundled-only cannot be combined with --lean-path or --lake".to_owned());
    }
    if check {
        mode = Mode::Check;
    } else if in_place {
        mode = Mode::InPlace;
    }

    Ok(Cli {
        mode,
        bundled_only,
        use_lake,
        lean_paths,
        extensions,
        jobs: jobs.unwrap_or_else(default_jobs),
        paths,
        show_help,
        show_version,
    })
}

fn lake_lean_paths() -> Result<Vec<PathBuf>, String> {
    let output = std::process::Command::new("lake")
        .args(["env", "printenv", "LEAN_PATH"])
        .output()
        .map_err(|error| format!("cannot run `lake env printenv LEAN_PATH`: {error}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "`lake env printenv LEAN_PATH` exited with {}: {}",
            output.status,
            stderr.trim()
        ));
    }
    let stdout = String::from_utf8(output.stdout)
        .map_err(|error| format!("`lake env printenv LEAN_PATH` was not UTF-8: {error}"))?;
    Ok(std::env::split_paths(stdout.trim())
        .filter(|path| !path.as_os_str().is_empty())
        .collect())
}

fn read_stdin() -> Result<String, String> {
    let mut bytes = Vec::new();
    io::stdin()
        .take((MAX_SOURCE_BYTES + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|error| format!("reading source: {error}"))?;
    if bytes.len() > MAX_SOURCE_BYTES {
        return Err(format!(
            "unsupported: source exceeds {MAX_SOURCE_BYTES} UTF-8 bytes"
        ));
    }
    String::from_utf8(bytes).map_err(|error| format!("source must be UTF-8: {error}"))
}

fn format_single_source(
    source: &str,
    bundled_only: bool,
    search_paths: &[PathBuf],
    extensions: &Extensions,
) -> Result<String, String> {
    let mut formatter = if search_paths.is_empty() {
        Formatter::with_context(bundled_only)
    } else {
        Formatter::with_search_path(search_paths)
    }
    .map_err(|error| error.to_string())?;
    if !extensions.is_empty() {
        formatter = formatter.with_extensions(extensions.clone());
    }
    let output = formatter
        .format(source)
        .map_err(|error| error.to_string())?;
    formatter.finish().map_err(|error| error.to_string())?;
    Ok(output)
}

fn run() -> Result<ExitCode, String> {
    let cli = parse_args()?;
    if cli.show_help {
        println!("{USAGE}");
        return Ok(ExitCode::SUCCESS);
    }
    if cli.show_version {
        println!("canolean {}", env!("CARGO_PKG_VERSION"));
        return Ok(ExitCode::SUCCESS);
    }

    let mut search_paths = cli.lean_paths;
    if cli.use_lake {
        search_paths.extend(lake_lean_paths()?);
    }

    let has_stdin = cli.paths.iter().any(|p| p.as_os_str() == "-");
    if has_stdin && cli.paths.len() > 1 {
        return Err("stdin ('-') cannot be combined with other paths".to_owned());
    }

    let use_stdin = cli.paths.is_empty() || has_stdin;
    match cli.mode {
        Mode::Stdout => {
            if cli.paths.len() > 1 {
                return Err("multiple inputs require --check or --in-place".to_owned());
            }
            let source = if use_stdin {
                read_stdin()?
            } else {
                let path = &cli.paths[0];
                if path.is_dir() {
                    return Err("directory inputs require --check or --in-place".to_owned());
                }
                read_source_file(path)?
            };
            let output =
                format_single_source(&source, cli.bundled_only, &search_paths, &cli.extensions)?;
            if cli.bundled_only {
                eprintln!("canolean: bundled-only context; unresolved imports were not loaded");
            }
            io::stdout()
                .lock()
                .write_all(output.as_bytes())
                .map_err(|error| format!("writing output: {error}"))?;
            Ok(ExitCode::SUCCESS)
        }
        Mode::Check if use_stdin => {
            let source = read_stdin()?;
            let output =
                format_single_source(&source, cli.bundled_only, &search_paths, &cli.extensions)?;
            if cli.bundled_only {
                eprintln!("canolean: bundled-only context; unresolved imports were not loaded");
            }
            if output != source {
                println!("<stdin>");
                Ok(ExitCode::from(1))
            } else {
                Ok(ExitCode::SUCCESS)
            }
        }
        Mode::InPlace if use_stdin => {
            Err("--in-place requires at least one file or directory".to_owned())
        }
        Mode::Check | Mode::InPlace => {
            let batch_mode = match cli.mode {
                Mode::Check => BatchMode::Check,
                Mode::InPlace => BatchMode::InPlace,
                Mode::Stdout => unreachable!(),
            };
            let files = collect_paths(&cli.paths)?;
            if files.is_empty() {
                return Ok(ExitCode::SUCCESS);
            }

            let reports = run_batch(
                &files,
                batch_mode,
                cli.bundled_only,
                &search_paths,
                &cli.extensions,
                cli.jobs,
            );
            if cli.bundled_only {
                eprintln!("canolean: bundled-only context; unresolved imports were not loaded");
            }
            let mut any_error = false;
            let mut any_changed = false;
            let mut stdout = io::stdout().lock();
            for report in reports {
                match report.outcome {
                    FileOutcome::Unchanged => {}
                    FileOutcome::Changed => {
                        any_changed = true;
                        if batch_mode == BatchMode::Check {
                            writeln!(stdout, "{}", report.path.display())
                                .map_err(|error| format!("writing output: {error}"))?;
                        }
                    }
                    FileOutcome::Error(error) => {
                        any_error = true;
                        eprintln!("canolean: {}: {error}", report.path.display());
                    }
                }
            }
            if any_error {
                Ok(ExitCode::from(2))
            } else if batch_mode == BatchMode::Check && any_changed {
                Ok(ExitCode::from(1))
            } else {
                Ok(ExitCode::SUCCESS)
            }
        }
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => code,
        Err(error) => {
            eprintln!("canolean: {error}");
            ExitCode::from(2)
        }
    }
}
