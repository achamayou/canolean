<h1>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/logo-light.svg">
    <img alt="Canolean: canonical Lean 4 formatter" src="docs/logo-light.svg" width="344">
  </picture>
</h1>

A canonical source formatter for Lean 4, written in Rust with no external dependencies and verified with [Aeneas](https://github.com/AeneasVerif/aeneas) against [`Canolean/CanonicalLeanSource.lean`](Canolean/CanonicalLeanSource.lean).
Given the same imports and syntax, two files with the same tokens and comments always format to the exact same output, regardless of how they were originally laid out.

Canolean only formats syntax it can handle safely.
If a file uses unsupported syntax, it fails with an error instead of guessing.

> [!NOTE]
> Canolean is experimental (`0.x`).
> While formatting is canonical within a release, the canonical format itself may still change before `1.0`, and across future major releases.

## Install and run

Requires Rust 1.88+ and Lean 4.36.0 (pinned in `lean-toolchain`, providing `lean` and `leanc`).

Install [Canolean 0.1.1 from crates.io](https://crates.io/crates/canolean/0.1.1):

```sh
cargo install canolean --version 0.1.1
printf 'def  answer:=42' | canolean
canolean --check --bundled-only path/to/lean
canolean --in-place --bundled-only --ext verso path/to/lean
```

See [Getting started](docs/getting-started.md) for building from a repository checkout.

Output of `canolean examples/Basic.lean` using the [included example](examples/Basic.lean):

```lean
/-- A binary tree carrying values at its leaves. -/
inductive Tree (α : Type) where
  | leaf (value : α)
  | node (left right : Tree α)
deriving Repr

def Tree.size : Tree α → Nat
  | .leaf _ => 1
  | .node l r => l.size + r.size

def Tree.mirror : Tree α → Tree α
  | .leaf x => .leaf x
  | .node l r => .node r.mirror l.mirror

theorem Tree.size_mirror (t : Tree α) : t.mirror.size = t.size := by
  induction t with
    | leaf x =>
      rfl
    | node l r ihl ihr =>
      simp [mirror, size, ihl, ihr]
      exact Nat.add_comm r.size l.size
```

## Documentation

- [Getting started](docs/getting-started.md): requirements, installation, building from source and first runs.
- [Command line](docs/command-line.md): modes, options, imports, exit status, errors and runtime lookup.
- [Scope and limits](docs/scope-and-limits.md): supported syntax, coverage of Lean 4.36.0 and `microsoft/CCF`, and refusals.
- [Extensions](docs/extensions.md): the `Extension` trait and the built-in Verso extension.
- [Performance](docs/performance.md): benchmarks against leanfmt and memory use.
- [How it works](docs/how-it-works.md): the steps from parsing to layout choice, and the terms they use.
- [Verification](docs/verification.md): the theorem, the verified code and its assumptions.
- [Tests](docs/tests.md): the test suites, the corpus checks, and what CI enforces.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for development setup, test commands, and proof verification instructions.

## License

Licensed under the [MIT License](LICENSE).
