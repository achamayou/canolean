## Summary

<!-- Briefly describe what this PR changes and why. -->

## Verification

- [ ] `cargo fmt --check`
- [ ] `cargo clippy --offline --all-targets -- -D warnings -F unsafe_code`
- [ ] `cargo test --offline --release -- --test-threads=1`
- [ ] `lake build` and `cargo run --offline --release -- --check --lake Canolean.lean Canolean examples/Imported.lean`
- [ ] No external Cargo dependencies added
- [ ] Added focused regression tests for new or fixed behavior
- [ ] If grammar or toolchain changed: ran `lean grammar/Extract.lean`
- [ ] If `src/lib.rs`, the verified core (`src/*_core.rs`, `src/ranked.rs`), `Canolean/CanonicalLeanSource.lean`, or `proofs/` changed: ran `proofs/check.sh` and committed updated `proofs/llbc` / `proofs/generated` artifacts
