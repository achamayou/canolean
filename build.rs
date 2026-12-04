use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut hash: u64 = 0xcbf29ce484222325;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    hash
}

fn run(program: impl AsRef<Path>, arguments: &[&str]) {
    let program = program.as_ref();
    let status = Command::new(program)
        .args(arguments)
        .status()
        .unwrap_or_else(|error| panic!("failed to run {}: {error}", program.display()));
    assert!(
        status.success(),
        "{} exited with {status}",
        program.display()
    );
}

fn lean_output(flag: &str) -> Result<String, String> {
    let output = Command::new("lean")
        .arg(flag)
        .output()
        .map_err(|error| format!("could not run `lean {flag}`: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "`lean {flag}` exited with {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    String::from_utf8(output.stdout)
        .map(|text| text.trim().to_owned())
        .map_err(|error| format!("`lean {flag}` returned invalid UTF-8: {error}"))
}

fn check_lean(expected: &str) -> Result<(String, String, PathBuf), String> {
    let actual = lean_output("--short-version")?;
    if actual != expected {
        return Err(format!("found Lean {actual}"));
    }
    let sysroot = lean_output("--print-prefix")?;
    let leanc = Path::new(&sysroot)
        .join("bin")
        .join(format!("leanc{}", env::consts::EXE_SUFFIX));
    if !leanc.is_file() {
        return Err(format!("could not find `leanc` at {}", leanc.display()));
    }
    Ok((sysroot, lean_output("--print-libdir")?, leanc))
}

fn main() {
    println!("cargo:rerun-if-changed=bridge/Frontend.lean");
    // The frontend embeds the list of names it reports a grammar with.
    println!("cargo:rerun-if-changed=grammar/lean.vocabulary");
    println!("cargo:rerun-if-changed=lean-toolchain");
    println!("cargo:rerun-if-env-changed=ELAN_TOOLCHAIN");
    println!("cargo:rerun-if-env-changed=PATH");
    println!("cargo:rerun-if-env-changed=DOCS_RS");

    let output_dir = PathBuf::from(env::var_os("OUT_DIR").expect("OUT_DIR is set"));
    let executable = output_dir.join(if cfg!(windows) {
        "canolean-frontend.exe"
    } else {
        "canolean-frontend"
    });
    let executable = executable.to_str().expect("frontend path is UTF-8");

    if env::var_os("DOCS_RS").is_some() {
        // docs.rs builds rustdoc without a Lean toolchain installed.
        fs::write(executable, []).expect("write placeholder frontend for docs.rs");
        println!("cargo:rustc-env=CANOLEAN_FRONTEND={executable}");
        println!(
            "cargo:rustc-env=CANOLEAN_FRONTEND_HASH={:016x}",
            fnv1a64(&[])
        );
        println!("cargo:rustc-env=CANOLEAN_LEAN_SYSROOT=");
        return;
    }

    let pin = include_str!("lean-toolchain").trim();
    let expected = pin
        .strip_prefix("leanprover/lean4:v")
        .expect("lean-toolchain must pin a Lean 4 release");
    let (sysroot, libdir, leanc) = match check_lean(expected) {
        Ok(tools) => tools,
        Err(reason) => {
            let reason = reason.replace(['\r', '\n'], " ");
            println!(
                "cargo::error=Canolean requires {pin} to build its Lean helper: {reason}. \
                 Run `elan toolchain install {pin}` and make that toolchain's `lean` available on PATH."
            );
            return;
        }
    };

    let c_source = output_dir.join("Frontend.c");
    let c_source = c_source.to_str().expect("generated C path is UTF-8");

    run("lean", &["-c", c_source, "bridge/Frontend.lean"]);
    // As Lake compiles a release build. Without optimisation, the frontend's
    // own code runs many times slower. `-leanshared` tells `leanc` not to also
    // link the static Lean libraries alongside the shared ones.
    if cfg!(windows) {
        run(
            &leanc,
            &[
                "-O3",
                "-DNDEBUG",
                "-leanshared",
                "-o",
                executable,
                c_source,
                "-lleanshared",
                "-lleanshared_2",
                "-lleanshared_1",
                "-lInit_shared",
            ],
        );
    } else {
        let rpath = format!("-Wl,-rpath,{libdir}");
        run(
            &leanc,
            &[
                "-O3",
                "-DNDEBUG",
                "-leanshared",
                "-o",
                executable,
                c_source,
                "-lleanshared",
                &rpath,
            ],
        );
    }

    let frontend_bytes = fs::read(executable).expect("read compiled frontend binary");
    println!("cargo:rustc-env=CANOLEAN_FRONTEND={executable}");
    println!(
        "cargo:rustc-env=CANOLEAN_FRONTEND_HASH={:016x}",
        fnv1a64(&frontend_bytes)
    );
    // Where the frontend finds Lean's libraries: those of the toolchain it is built with.
    println!("cargo:rustc-env=CANOLEAN_LEAN_SYSROOT={sysroot}");
}
