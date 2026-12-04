use std::fs;
use std::path::{Path, PathBuf};

pub(crate) fn lean_sources(dir: &Path, files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap_or_else(|error| panic!("{}: {error}", dir.display())) {
        let entry = entry.unwrap();
        let kind = entry.file_type().unwrap();
        let path = entry.path();
        if kind.is_dir() && !entry.file_name().to_string_lossy().starts_with('.') {
            lean_sources(&path, files);
        } else if kind.is_file() && path.extension().is_some_and(|ext| ext == "lean") {
            files.push(path);
        }
    }
}

pub(crate) fn ccf_sources() -> (PathBuf, Vec<PathBuf>) {
    let root =
        PathBuf::from(std::env::var_os("CANOLEAN_CCF_CORPUS").expect("set CANOLEAN_CCF_CORPUS"));
    let mut files = Vec::new();
    for subdir in ["lean", "tests/cft_scenarios"] {
        lean_sources(&root.join(subdir), &mut files);
    }
    files.sort_unstable();
    assert_eq!(
        files.len(),
        159,
        "expected the pinned CCF snapshot without build artifacts"
    );
    (root, files)
}
