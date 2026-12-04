---
title: Home
layout: home
nav_order: 1
---

# Canolean
{: .fs-9 }

A canonical source formatter for Lean 4, written in Rust with no external dependencies and verified with [Aeneas](https://github.com/AeneasVerif/aeneas) against [`Canolean/CanonicalLeanSource.lean`](https://github.com/achamayou/canolean/blob/main/Canolean/CanonicalLeanSource.lean).
{: .fs-6 .fw-300 }

[Getting started](getting-started.md){: .btn .btn-primary .fs-5 .mb-4 .mb-md-0 .mr-2 }
[View on crates.io](https://crates.io/crates/canolean){: .btn .fs-5 .mb-4 .mb-md-0 .mr-2 }
[View on GitHub](https://github.com/achamayou/canolean){: .btn .fs-5 .mb-4 .mb-md-0 }

---

Given the same imports and syntax, two files with the same tokens and comments always format to the exact same output, regardless of how they were originally laid out.

Canolean only formats syntax it can handle safely.
If a file uses unsupported syntax, it fails with an error instead of guessing.

{: .note }
Canolean is experimental (`0.x`).
While formatting is canonical within a release, the canonical format itself may still change before `1.0`, and across future major releases.

## Quick start

Requires Rust 1.88+ and Lean 4.36.0.

Install [Canolean 0.1.1 from crates.io](https://crates.io/crates/canolean/0.1.1):

```sh
cargo install canolean --version 0.1.1
canolean --check --bundled-only path/to/lean
canolean --in-place --bundled-only path/to/lean
```

See [Getting started](getting-started.md) for installation, source builds and usage details.
