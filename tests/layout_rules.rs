mod common;

use canolean::Formatter;
use common::{ccf_sources, lean_sources};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Drops the token texts from a rule description, keeping its shape.
fn shape(rule: &str) -> String {
    let mut result = String::new();
    let mut quoted = false;
    for c in rule.chars() {
        if c == '`' {
            quoted = !quoted;
            if quoted {
                result.push('_');
            }
        } else if !quoted {
            result.push(c);
        }
    }
    result
}

#[test]
#[ignore = "requires a clean CCF source snapshot at CANOLEAN_CCF_CORPUS"]
fn every_candidate_layout_of_the_ccf_corpus_is_certified() {
    let (root, files) = ccf_sources();
    let next = AtomicUsize::new(0);
    let results = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = files.get(index) else {
                        break;
                    };
                    let mut formatter = Formatter::with_context(true).unwrap();
                    let source = fs::read_to_string(path).unwrap();
                    let result = formatter.layout_rules(&source);
                    formatter.finish().unwrap();
                    results.lock().unwrap().push((index, result));
                }
            });
        }
    });
    let mut results = results.into_inner().unwrap();
    results.sort_unstable_by_key(|(index, _)| *index);

    let mut certified = 0;
    let mut clauses = 0;
    let mut errors: BTreeMap<String, Vec<&Path>> = BTreeMap::new();
    let mut shapes: BTreeMap<String, (usize, String)> = BTreeMap::new();
    for (index, result) in &results {
        let path = files[*index].strip_prefix(&root).unwrap();
        match result {
            Ok(rules) => {
                clauses += rules.len();
                certified += usize::from(rules.iter().all(|(proved, _)| *proved));
                for (_, rule) in rules.iter().filter(|(proved, _)| !proved) {
                    let entry = shapes
                        .entry(shape(rule))
                        .or_insert_with(|| (0, format!("{}: {rule}", path.display())));
                    entry.0 += 1;
                }
            }
            Err(error) => errors.entry(error.to_string()).or_default().push(path),
        }
    }
    let mut shapes: Vec<_> = shapes.into_iter().collect();
    shapes.sort_by_key(|(_, (count, _))| std::cmp::Reverse(*count));
    for (shape, (count, example)) in &shapes {
        println!("{count:6}  {shape}\n        e.g. {example}");
    }
    for (error, paths) in &errors {
        println!(
            "{:6}  ERROR {error}\n        e.g. {}",
            paths.len(),
            paths[0].display()
        );
    }
    println!(
        "{certified} of {} files certified, {clauses} clauses",
        files.len()
    );
    assert_eq!(certified, files.len());
}

/// The assumption the formatter rests on, tested against the real parser:
/// Lean reads every candidate layout of a certified module as the input.
#[test]
#[ignore = "requires a clean CCF source snapshot at CANOLEAN_CCF_CORPUS"]
fn lean_accepts_sampled_candidate_layouts_of_the_ccf_corpus() {
    let (_, files) = ccf_sources();
    let samples = std::env::var("CANOLEAN_LAYOUT_SAMPLES")
        .ok()
        .and_then(|count| count.parse().ok())
        .unwrap_or(7);
    let next = AtomicUsize::new(0);
    let failures = Mutex::new(Vec::new());
    let checked = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = files.get(index) else {
                        break;
                    };
                    let mut formatter = Formatter::with_context(true).unwrap();
                    let source = fs::read_to_string(path).unwrap();
                    match formatter.candidate_layouts(&source, index as u64 + 1, samples) {
                        Err(error) => failures
                            .lock()
                            .unwrap()
                            .push(format!("{}: {error}", path.display())),
                        Ok(layouts) => {
                            for (sample, layout) in layouts.iter().enumerate() {
                                checked.fetch_add(1, Ordering::Relaxed);
                                if !formatter.reparses_identically(&source, layout).unwrap() {
                                    let dump = std::env::temp_dir()
                                        .join(format!("canolean-rejected-{index}-{sample}.lean"));
                                    fs::write(&dump, layout).unwrap();
                                    failures.lock().unwrap().push(format!(
                                        "{}: sample {sample} is not read as the input; see {}",
                                        path.display(),
                                        dump.display()
                                    ));
                                }
                            }
                        }
                    }
                    formatter.finish().unwrap();
                }
            });
        }
    });
    let failures = failures.into_inner().unwrap();
    for failure in &failures {
        println!("{failure}");
    }
    println!(
        "{} layouts checked, {} rejected",
        checked.into_inner(),
        failures.len()
    );
    assert!(failures.is_empty());
}

/// The layout rules tested beyond the formatter's own layouts: separators are
/// mutated at random wherever the rules allow, and Lean must still read every
/// sampled layout as the input. A rejection is a rule the model lacks.
#[test]
#[ignore = "requires a clean CCF source snapshot at CANOLEAN_CCF_CORPUS"]
fn lean_accepts_mutated_layouts_the_rules_allow() {
    let (root, mut files) = ccf_sources();
    let number = |name: &str, default: u64| {
        std::env::var(name)
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(default)
    };
    let seed = number("CANOLEAN_FUZZ_SEED", 1);
    let attempts = number("CANOLEAN_FUZZ_ATTEMPTS", 400) as usize;
    // A control: without the rules, Lean must object to some mutations.
    let unchecked = std::env::var_os("CANOLEAN_FUZZ_UNCHECKED").is_some();
    let only = std::env::var("CANOLEAN_FUZZ_FILE").ok();
    files.retain(|path| only.as_ref().is_none_or(|only| path.ends_with(only)));
    let next = AtomicUsize::new(0);
    let reports = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = files.get(index) else {
                        break;
                    };
                    let mut formatter = Formatter::with_context(true).unwrap();
                    let source = fs::read_to_string(path).unwrap();
                    let report = formatter.fuzz_layout_rules(
                        &source,
                        seed + index as u64,
                        attempts,
                        unchecked,
                    );
                    formatter.finish().unwrap();
                    reports.lock().unwrap().push((index, report));
                }
            });
        }
    });
    let (mut kept, mut refused, mut layouts, mut failures) = (0, 0, 0, 0);
    for (index, report) in reports.into_inner().unwrap() {
        let path = files[index].strip_prefix(&root).unwrap().display();
        match report {
            Err(error) => {
                failures += 1;
                println!("{path}: {error}");
            }
            Ok(report) => {
                kept += report.kept;
                refused += report.refused;
                layouts += report.layouts;
                failures += report.failures.len();
                for failure in report.failures.iter().take(2) {
                    println!("{path}: {}", failure.chars().take(1500).collect::<String>());
                }
            }
        }
    }
    println!(
        "{kept} mutations allowed, {refused} refused, {layouts} layouts read, {failures} not read as the input"
    );
    if unchecked {
        assert_ne!(
            failures, 0,
            "the control found nothing for the rules to prevent"
        );
    } else {
        assert_eq!(failures, 0);
    }
}

/// The sources of Lean itself, which every toolchain ships: `Init`, `Std` and
/// `Lean`. With `CANOLEAN_SOURCES_STRIDE=n`, every n-th file, and with
/// `CANOLEAN_SOURCES_ONLY`, the files whose path ends with it.
fn toolchain_sources() -> (PathBuf, Vec<PathBuf>) {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").unwrap_or_else(|| env!("CANOLEAN_LEAN_SYSROOT").into());
    let root = PathBuf::from(sysroot).join("src/lean");
    let mut files = Vec::new();
    for library in ["Init", "Std", "Lean"] {
        lean_sources(&root.join(library), &mut files);
    }
    files.sort_unstable();
    let only = std::env::var("CANOLEAN_SOURCES_ONLY").ok();
    files.retain(|path| only.as_ref().is_none_or(|only| path.ends_with(only)));
    let stride = std::env::var("CANOLEAN_SOURCES_STRIDE")
        .ok()
        .and_then(|stride| stride.parse().ok())
        .unwrap_or(1);
    (root, files.into_iter().step_by(stride).collect())
}

#[derive(Default)]
struct Tally {
    certified: usize,
    refused: usize,
    layouts: usize,
    kept: usize,
    declined: usize,
    failures: Vec<String>,
}

/// The layout rules tested on a second corpus, written by other hands in
/// other styles: Lean's own sources. Most files use syntax the formatter
/// does not support and are refused. For each of the others, Lean must read
/// candidate layouts as the input, and layouts whose separators were changed
/// at random wherever the rules allow.
#[test]
#[ignore = "takes several minutes"]
fn lean_reads_layouts_of_its_own_sources() {
    let number = |name: &str, default: u64| {
        std::env::var(name)
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(default)
    };
    let seed = number("CANOLEAN_FUZZ_SEED", 1);
    let attempts = number("CANOLEAN_FUZZ_ATTEMPTS", 400) as usize;
    let samples = number("CANOLEAN_LAYOUT_SAMPLES", 7) as usize;
    let threads = number("CANOLEAN_TEST_THREADS", 4);
    let (root, files) = toolchain_sources();
    let next = AtomicUsize::new(0);
    let tally = Mutex::new(Tally::default());
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = files.get(index) else {
                        break;
                    };
                    let name = path.strip_prefix(&root).unwrap().display().to_string();
                    let source = fs::read_to_string(path).unwrap();
                    // Every import of these files is bundled, so nothing is
                    // left out of the context; the mode admits more commands.
                    let mut formatter = Formatter::with_context(true).unwrap();
                    let layouts =
                        formatter.candidate_layouts(&source, seed + index as u64, samples);
                    let Ok(layouts) = layouts else {
                        tally.lock().unwrap().refused += 1;
                        formatter.finish().unwrap();
                        continue;
                    };
                    let mut failures = Vec::new();
                    for (sample, layout) in layouts.iter().enumerate() {
                        if !formatter.reparses_identically(&source, layout).unwrap() {
                            failures.push(format!(
                                "{name}: candidate layout {sample} is not read as the input"
                            ));
                        }
                    }
                    let report = formatter
                        .fuzz_layout_rules(&source, seed + index as u64, attempts, false)
                        .unwrap();
                    formatter.finish().unwrap();
                    for failure in report.failures.iter().take(2) {
                        failures.push(format!(
                            "{name}: {}",
                            failure.chars().take(1500).collect::<String>()
                        ));
                    }
                    let mut tally = tally.lock().unwrap();
                    tally.certified += 1;
                    tally.layouts += layouts.len() + report.layouts;
                    tally.kept += report.kept;
                    tally.declined += report.refused;
                    tally.failures.extend(failures);
                }
            });
        }
    });
    let tally = tally.into_inner().unwrap();
    for failure in &tally.failures {
        println!("{failure}");
    }
    println!(
        "{} of {} files certified, {} refused; {} mutations allowed, {} refused; {} layouts read, {} not read as the input",
        tally.certified,
        files.len(),
        tally.refused,
        tally.kept,
        tally.declined,
        tally.layouts,
        tally.failures.len()
    );
    assert!(tally.failures.is_empty());
    // Enough files for the test to mean something.
    assert!(
        tally.certified * 8 >= files.len(),
        "only {} files certified",
        tally.certified
    );
}

/// The layout rules tested on syntax the formatter does not lay out. Rules
/// are derived for every file of Lean's own sources that the frontend reads,
/// whether or not the formatter supports its syntax. Starting from the file
/// as it is written, separators are changed at random wherever the rules
/// allow, and Lean must still read the result as the input.
///
/// A file whose own layout does not meet the rules derived for it is counted
/// apart: the rules then ask for more than Lean does. The most frequent of
/// those rules are printed.
#[test]
#[ignore = "takes several minutes"]
fn lean_reads_mutations_of_its_own_sources_as_written() {
    let number = |name: &str, default: u64| {
        std::env::var(name)
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(default)
    };
    let seed = number("CANOLEAN_FUZZ_SEED", 1);
    // Attempts cost little next to the reading of the result by Lean.
    let attempts = number("CANOLEAN_FUZZ_ATTEMPTS", 4000) as usize;
    let threads = number("CANOLEAN_TEST_THREADS", 4);
    // Names each file as it is started, to find one that does not finish.
    let progress = std::env::var_os("CANOLEAN_PROGRESS").is_some();
    let (root, files) = toolchain_sources();
    let next = AtomicUsize::new(0);
    let tally = Mutex::new((Tally::default(), BTreeMap::<String, (usize, String)>::new()));
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = files.get(index) else {
                        break;
                    };
                    let name = path.strip_prefix(&root).unwrap().display().to_string();
                    if progress {
                        eprintln!("start {index} {name}");
                    }
                    let source = fs::read_to_string(path).unwrap();
                    let mut formatter = Formatter::with_context(true).unwrap();
                    let report =
                        formatter.fuzz_written_layout(&source, seed + index as u64, attempts);
                    if progress {
                        eprintln!("done {index}");
                    }
                    formatter.finish().unwrap();
                    let mut tally = tally.lock().unwrap();
                    match report {
                        Ok(report) => {
                            tally.0.certified += 1;
                            tally.0.layouts += report.layouts;
                            tally.0.kept += report.kept;
                            tally.0.declined += report.refused;
                            for failure in report.failures.iter().take(2) {
                                let failure = failure.chars().take(1500).collect::<String>();
                                tally.0.failures.push(format!("{name}: {failure}"));
                            }
                        }
                        Err(error) => {
                            tally.0.refused += 1;
                            let message = error.to_string();
                            let reason = message.split(": ").skip(1).collect::<Vec<_>>().join(": ");
                            let entry = tally
                                .1
                                .entry(shape(&reason))
                                .or_insert((0, format!("{name}: {reason}")));
                            entry.0 += 1;
                        }
                    }
                }
            });
        }
    });
    let (tally, reasons) = tally.into_inner().unwrap();
    let mut reasons: Vec<_> = reasons.into_iter().collect();
    reasons.sort_by_key(|(_, (count, _))| std::cmp::Reverse(*count));
    for (reason, (count, example)) in reasons.iter().take(number("CANOLEAN_REASONS", 25) as usize) {
        println!(
            "{count:6}  {}\n        e.g. {}",
            reason.chars().take(300).collect::<String>(),
            example.chars().take(400).collect::<String>()
        );
    }
    for failure in &tally.failures {
        println!("{failure}");
    }
    println!(
        "{} of {} files with rules their layout meets, {} without; {} mutations allowed, {} refused; {} layouts read, {} not read as the input",
        tally.certified,
        files.len(),
        tally.refused,
        tally.kept,
        tally.declined,
        tally.layouts,
        tally.failures.len()
    );
    assert!(tally.failures.is_empty());
    assert!(
        tally.certified * 8 >= files.len(),
        "only {} files have rules",
        tally.certified
    );
}

#[test]
#[ignore = "fuzzes every Verso file in the pinned Lean toolchain"]
fn verso_extension_preserves_parse_on_lean_verso_sources() {
    let number = |name: &str, default: u64| {
        std::env::var(name)
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(default)
    };
    let (root, mut all_files) = toolchain_sources();
    lean_sources(&root.join("lake"), &mut all_files);
    all_files.sort_unstable();
    let files: Vec<_> = all_files
        .into_iter()
        .filter(|path| {
            fs::read_to_string(path)
                .map(|text| text.contains("doc.verso"))
                .unwrap_or(false)
        })
        .collect();
    assert!(
        !files.is_empty(),
        "expected Verso files in Lean toolchain sources"
    );
    let seed = number("CANOLEAN_FUZZ_SEED", 1);
    let attempts = number("CANOLEAN_FUZZ_ATTEMPTS", 150) as usize;
    let jobs = number("CANOLEAN_CORPUS_JOBS", 8) as usize;
    let next = AtomicUsize::new(0);
    let results: Mutex<(usize, usize, usize, Vec<String>)> = Mutex::new((0, 0, 0, Vec::new()));
    let exts = canolean::ext::Extensions::new().with(canolean::ext::VersoExtension::new());
    std::thread::scope(|scope| {
        for _ in 0..jobs.min(files.len()).max(1) {
            scope.spawn(|| {
                let mut formatter = Formatter::with_context(true)
                    .unwrap()
                    .with_extensions(exts.clone());
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = files.get(index) else {
                        break;
                    };
                    let name = path.strip_prefix(&root).unwrap().display().to_string();
                    let source = fs::read_to_string(path).unwrap();
                    match formatter.format(&source) {
                        Ok(output) => {
                            let same = formatter.reparses_identically(&source, &output).unwrap();
                            let idempotent = formatter.format(&output).unwrap() == output;
                            let report = formatter
                                .fuzz_layout_rules(&source, seed + index as u64, attempts, false)
                                .unwrap();
                            let mut r = results.lock().unwrap();
                            r.0 += 1;
                            r.2 += report.layouts;
                            if !same {
                                r.3.push(format!(
                                    "{name}: formatted output did not reparse identically"
                                ));
                            }
                            if !idempotent {
                                r.3.push(format!("{name}: formatted output was not idempotent"));
                            }
                            for failure in report.failures.iter().take(2) {
                                r.3.push(format!("{name}: {failure}"));
                            }
                        }
                        Err(_) => {
                            results.lock().unwrap().1 += 1;
                        }
                    }
                }
                formatter.finish().unwrap();
            });
        }
    });
    let (certified, refused, layouts, failures) = results.into_inner().unwrap();
    for f in &failures {
        println!("FAILURE: {f}");
    }
    println!(
        "Verso toolchain sources: {certified} certified, {refused} refused (of {}); {layouts} mutated layouts read, {} failures",
        files.len(),
        failures.len()
    );
    assert!(failures.is_empty(), "{failures:#?}");
    assert!(
        certified * 4 >= files.len() * 3,
        "expected at least 75% of Verso files certified, got {certified} of {}",
        files.len()
    );
}

/// The converse of the layout rules. A rule marked necessary lets the cover
/// check discard every candidate layout that breaks it, so Lean must read no
/// such layout as the input. Each file is tried twice: from the formatter's
/// candidates with one break taken, and from the file as written with one
/// separator changed so as to break one necessary rule. Every kind of
/// necessary rule is broken in some file, if it can be. The rules that ask
/// for more than Lean does are printed, then the kinds that no layout broke.
fn necessary_rules_hold(root: &Path, files: &[PathBuf]) {
    let number = |name: &str, default: u64| {
        std::env::var(name)
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(default)
    };
    let seed = number("CANOLEAN_FUZZ_SEED", 1);
    let attempts = number("CANOLEAN_FUZZ_ATTEMPTS", 4000) as usize;
    let reads = number("CANOLEAN_LAYOUT_SAMPLES", 7) as usize;
    let threads = number("CANOLEAN_TEST_THREADS", 4);
    let next = AtomicUsize::new(0);
    #[derive(Default)]
    struct Found {
        candidates: usize,
        written: usize,
        layouts: usize,
        failures: BTreeMap<String, (usize, String)>,
        /// For each kind of necessary rule, the files that have it and
        /// whether a layout that breaks it was read.
        kinds: BTreeMap<String, (usize, bool)>,
    }
    let found = Mutex::new(Found::default());
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = files.get(index) else {
                        break;
                    };
                    let name = path.strip_prefix(root).unwrap().display().to_string();
                    let source = fs::read_to_string(path).unwrap();
                    let mut formatter = Formatter::with_context(true).unwrap();
                    let seed = seed + index as u64;
                    // The kinds of rule that a layout read so far breaks.
                    let covered: std::collections::HashSet<String> = {
                        let found = found.lock().unwrap();
                        let covered = found.kinds.iter().filter(|(_, (_, tried))| *tried);
                        covered.map(|(kind, _)| kind.clone()).collect()
                    };
                    let reports = [true, false].map(|candidates| {
                        formatter.fuzz_necessary_rules(
                            &source, seed, attempts, reads, candidates, &covered,
                        )
                    });
                    formatter.finish().unwrap();
                    let mut found = found.lock().unwrap();
                    for (candidates, report) in [true, false].into_iter().zip(reports) {
                        let Ok(report) = report else {
                            continue;
                        };
                        if candidates {
                            found.candidates += 1;
                        } else {
                            found.written += 1;
                            for kind in &report.kinds {
                                found.kinds.entry(kind.clone()).or_default().0 += 1;
                            }
                        }
                        found.layouts += report.layouts;
                        for kind in report.tried {
                            found.kinds.entry(kind).or_default().1 = true;
                        }
                        for failure in &report.failures {
                            for line in failure.lines().filter(|line| line.contains("breaks: ")) {
                                let rule = line.trim().split(": ").nth(1).unwrap_or_default();
                                let entry = found
                                    .failures
                                    .entry(shape(rule))
                                    .or_insert((0, format!("{name}: {failure}")));
                                entry.0 += 1;
                            }
                        }
                    }
                }
            });
        }
    });
    let found = found.into_inner().unwrap();
    let listed = number("CANOLEAN_REASONS", 25) as usize;
    let mut failures: Vec<_> = found.failures.iter().collect();
    failures.sort_by_key(|(_, (count, _))| std::cmp::Reverse(*count));
    for (reason, (count, example)) in failures.iter().take(listed) {
        println!(
            "{count:6}  {}\n        e.g. {}",
            reason.chars().take(300).collect::<String>(),
            example.chars().take(900).collect::<String>()
        );
    }
    let mut untried: Vec<_> = found
        .kinds
        .iter()
        .filter(|(_, (_, tried))| !tried)
        .collect();
    untried.sort_by_key(|(_, (files, _))| std::cmp::Reverse(*files));
    for (kind, (files, _)) in untried.iter().take(listed) {
        println!("{files:6}  files have a necessary rule no layout broke: {kind}");
    }
    let failed: usize = found.failures.values().map(|(count, _)| count).sum();
    println!(
        "{} of {} files with candidates, {} with rules as written; {} of {} kinds of necessary rule broken; {} layouts that break a necessary rule read, {} rules broken by a layout read as the input",
        found.candidates,
        files.len(),
        found.written,
        found.kinds.len() - untried.len(),
        found.kinds.len(),
        found.layouts,
        failed
    );
    assert_eq!(failed, 0);
    assert!(found.layouts > 0, "no layout breaks a necessary rule");
}

/// On Lean's own sources.
#[test]
#[ignore = "takes several minutes"]
fn lean_reads_no_layout_that_breaks_a_necessary_rule() {
    let (root, files) = toolchain_sources();
    necessary_rules_hold(&root, &files);
}

/// On the CCF corpus, where the cover check does discard layouts by a
/// necessary rule.
#[test]
#[ignore = "requires a clean CCF source snapshot at CANOLEAN_CCF_CORPUS"]
fn lean_accepts_no_ccf_layout_that_breaks_a_necessary_rule() {
    let (root, files) = ccf_sources();
    necessary_rules_hold(&root, &files);
}
