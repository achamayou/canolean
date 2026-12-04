mod common;

use canolean::Formatter;
use common::ccf_sources;
use std::fs;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

#[test]
#[ignore = "requires a clean CCF source snapshot at CANOLEAN_CCF_CORPUS"]
fn ccf_lean_corpus_is_read_as_the_input_and_idempotent() {
    let (root, files) = ccf_sources();
    let jobs = std::env::var("CANOLEAN_CCF_JOBS")
        .unwrap_or_else(|_| "4".to_owned())
        .parse::<usize>()
        .ok()
        .filter(|&jobs| jobs > 0)
        .expect("CANOLEAN_CCF_JOBS must be a positive integer");
    let jobs = jobs.min(files.len());
    let next = AtomicUsize::new(0);
    let results = Mutex::new(Vec::with_capacity(files.len()));
    std::thread::scope(|scope| {
        for _ in 0..jobs {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = files.get(index) else {
                        break;
                    };
                    // The frontend never frees a replaced import environment, so a
                    // fresh one per file keeps memory bounded.
                    let mut formatter = Formatter::with_context(true).unwrap();
                    let source = fs::read_to_string(path).unwrap();
                    // The formatter does not parse its output. This test does:
                    // Lean must read it as the input, and formatting it again
                    // must change nothing.
                    let result = formatter.format(&source).and_then(|output| {
                        let same = formatter.reparses_identically(&source, &output)?;
                        let second = formatter.format(&output)?;
                        Ok((same, second == output))
                    });
                    formatter.finish().unwrap();
                    results.lock().unwrap().push((index, result));
                }
            });
        }
    });

    let mut results = results.into_inner().unwrap();
    results.sort_unstable_by_key(|(index, _)| *index);
    let mut passed = 0;
    for (index, result) in results {
        let relative = files[index].strip_prefix(&root).unwrap().display();
        match result {
            Ok((true, true)) => {
                passed += 1;
                println!("{relative}\tok");
            }
            Ok((false, _)) => println!("{relative}\tnot read as the input"),
            Ok((true, false)) => println!("{relative}\tnot idempotent"),
            Err(error) => println!(
                "{relative}\t{}",
                error.to_string().lines().next().unwrap_or_default()
            ),
        }
    }
    assert_eq!(
        passed,
        files.len(),
        "CCF files passed: {passed}/{}",
        files.len()
    );
}
