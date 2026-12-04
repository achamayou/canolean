# Contributing to Canolean

Thank you for your interest in contributing to Canolean.
Because Canolean is a formally verified bounded formatter, contributions should preserve both its canonicality guarantees and its fail-closed design.

## Prerequisites

- **Rust 1.88+** (dependency-free crate; builds offline once the Rust toolchain is installed).
- **Lean 4.36.0** via [elan](https://github.com/leanprover/elan), matching the root [`lean-toolchain`](lean-toolchain).
- For changes touching the verified core (`src/canonical_core.rs`, `src/ranked_core.rs`, `src/ranked.rs`, `src/layout_core.rs`, or `proofs/`): the pinned Aeneas/Charon release and Rust extraction toolchain configured in [`.github/workflows/ci.yml`](.github/workflows/ci.yml) and [`proofs/check.sh`](proofs/check.sh).

## Development workflow

Build and run the unit and CLI test suites:

```sh
cargo fmt --check
cargo clippy --offline --all-targets -- -D warnings -F unsafe_code
cargo test --offline --release -- --test-threads=1
```

Check the specification, guard semantics, and Lean formatting:

```sh
lake build
target/release/canolean --check --lake Canolean.lean Canolean examples/Imported.lean
```

Run mutation tests against Lean's own toolchain sources (use `CANOLEAN_SOURCES_STRIDE=5` or `10` for a faster subset):

```sh
CANOLEAN_SOURCES_STRIDE=10 cargo test --offline --release --test layout_rules -- lean_reads --ignored --nocapture
```

To also run the `microsoft/CCF` corpus checks, point `CANOLEAN_CCF_CORPUS` to a clean checkout of the revision pinned in [`.github/workflows/ci.yml`](.github/workflows/ci.yml):

```sh
export CANOLEAN_CCF_CORPUS=/path/to/CCF
cargo test --offline --release --test ccf_corpus -- --ignored --nocapture
```

## Updating grammar data

If you upgrade `lean-toolchain` or change the `--bundled-only` shims in `bridge/Frontend.lean` and `grammar/Extract.lean`, regenerate the grammar files and commit them:

```sh
lean grammar/Extract.lean
```

See [`grammar/FORMAT.md`](grammar/FORMAT.md) for the skeleton format.

## Formal verification

- Do not modify [`Canolean/CanonicalLeanSource.lean`](Canolean/CanonicalLeanSource.lean) without explicit discussion; it is the trusted specification.
- If you change any file hashed in `proofs/generated/provenance.txt` (`src/canonical_core.rs`, `src/ranked_core.rs`, `src/ranked.rs`, `src/layout_core.rs`) or any proof under `proofs/`, run:

```sh
AENEAS_HOME=/path/to/pinned/aeneas bash proofs/check.sh
```

Commit the updated `proofs/llbc/canonical_core.llbc`, `proofs/generated/CanonicalCore.lean`, and `proofs/generated/provenance.txt`.
CI checks that these artifacts are current, replays every proof module through `leanchecker`, and verifies via the kernel that every declaration uses only `[propext, Classical.choice, Quot.sound]`.
See [`proofs/README.md`](proofs/README.md) for details.

## Documentation site

The site under `docs/` is built by GitHub Pages with Jekyll and the [Just the Docs](https://just-the-docs.com/) theme.
`README.md` keeps only the introduction and quick start, which also appear on the Home and Getting started pages; keep them in sync.
To preview it locally (needs Ruby with its headers and a C toolchain):

```sh
cd docs
export BUNDLE_PATH=~/.cache/canolean-docs
bundle install
bundle exec jekyll serve
```

The site is then served at <http://127.0.0.1:4000/canolean/>.

## Pull request guidelines

- Keep changes focused and reviewable, matching the surrounding code and documentation style (one sentence per line in `README.md`).
- Do not add external Cargo dependencies; Canolean is intentionally dependency-free.
- Add focused regression tests (including layout-rule fuzzing where relevant) for any newly supported syntax or bug fix.
- Never silently fall back to best-effort formatting for unsupported syntax; refuse it with a clear error instead.
- All contributions are licensed under the [MIT License](LICENSE).
