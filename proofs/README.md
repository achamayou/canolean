# Canonicality proof

The proof targets the unchanged `Canolean/CanonicalLeanSource.lean`, not an idempotence
property or a replacement specification.

## Result

`CanonicalProof.certified_emitter_canonical` in `CertifiedEmitter.lean`
concludes

```lean
CanonicalLeanSource.CanonicalSource frontend input.contents source
```

for the text returned by the extracted emitter, under the premises below.
`source` is the text of a module that Lean accepts, that has the input's
syntax, tokens and comments, and that no other accepted layout of them
outranks. No premise says that Lean accepts `source`.

The premises are:

| Premise | Meaning |
| --- | --- |
| `contract` | `LayoutContract frontend rules`: the one assumption about Lean's parser, described below. |
| `accepted` | Lean accepted the input. |
| `hverified` | The extracted Rust `layout_core::verified` returned `true` for the pieces and clauses. |
| `hemit` | The extracted Rust `ranked_core::emit` returned the output. |
| `hprofile` | `Encoding`: the pieces hold the preferred separators of the module's boundary roles and its item texts. |
| `hrules` | The clauses handed to the core are the module's clauses. |
| `hsource` | The emitted string is the scalar sequence the core returned. |

`hverified`, `hcover` and `hemit` are about the code that runs:
`generated/CanonicalCore.lean` is produced from `src/layout_core.rs`,
`src/ranked_core.rs` and `src/canonical_core.rs` by Charon and Aeneas.
When the driver removes break options before certification (`Prepared::repair`),
`CanonicalProof.certified_repaired_emitter_canonical` in `CertifiedEmitter.lean`
still concludes `CanonicalSource frontend input.contents source` with `hprofile`
on the **unmodified** `BoundaryRole` pieces `original`, using
`layout_core::cover_verified` (`CoverProofs.lean`) and the converse parser
contract `NecessaryContract`: every candidate layout of `original` is shown to
lie inside the repaired set, violate a necessary clause, or be strictly
outranked by the emitted winner (by `(overflow, linefeeds)` or `breakCode`).

**The planner is not trusted.** No premise says its table is correct or that it
finds a minimum. The core checks the planner's full Bellman certificate for all
101 capped column states at every boundary, and the proof derives global
optimality from that check.

**No candidate layout is trusted either.** The rule checker proves the
clauses for every layout represented by the pieces it receives, and the
plan checker verifies optimality over that same set. With `hprofile`, that
set includes all of the specification's preferred layouts.

There is no assumed canonicality, minimization result, rank-equivalence axiom
or resource-bound premise.

## The assumption about Lean

Lean's parser cannot be reasoned about inside Lean: its core loops are
`partial`, and the tables it dispatches on live in environment extensions. So
the proof stops at a statement about the parser, `LayoutContract` in
[`LayoutRules.lean`](LayoutRules.lean):

```lean
def LayoutContract (frontend : Frontend) (rules : Contents → List Clause) : Prop :=
  ∀ m gaps, Accepted frontend m → gaps.length = m.gaps.length →
    (∀ gap ∈ gaps, blank gap) →
    satisfies gaps m.contents.items (rules m.contents) →
    ∃ m', Accepted frontend m' ∧ m'.contents = m.contents ∧ m'.gaps = gaps
```

If Lean accepts a module, it accepts the same tokens and comments under any
other whitespace of spaces and line feeds that satisfies the module's clauses,
and reads the same syntax. `rules` is what the formatter derives for a module;
where it can derive nothing it refuses the file.

`LayoutRules.lean` is definitions only, about 150 lines. A clause is a
disjunction of atoms. An atom says that one of Lean's seven whitespace checks
has a given truth value before a given token:

| Guard | Lean's check | Meaning in `Atom.eval` |
| --- | --- | --- |
| `ws` | `checkWsBefore` | the text since the previous token is not empty |
| `noWs` | `checkNoWsBefore` | it is empty |
| `linebreak` | `checkLinebreakBefore` | it has a line feed |
| `colGt` | `checkColGt` | the token starts to the right of the saved position |
| `colGe` | `checkColGe` | at or to the right of it |
| `colEq` | `checkColEq` | in its column |
| `lineEq` | `checkLineEq` | on its line |
| `colIs` | *(extension pin)* | in exact absolute column `anchor` |

[`Canolean/GuardSemantics.lean`](../Canolean/GuardSemantics.lean) is checked against the parser of
the formatter's toolchain. It proves that each of Lean's checks tests exactly
that property of the parser's position, its saved position and the whitespace
recorded after the preceding syntax, and that `withPosition`,
`withoutPosition` and `withPositionAfterLinebreak` set the saved position as
the rules assume. It says nothing about how the parser combines the checks.
That is the contract.

### How the clauses are derived

This part is not verified. It is what the contract is an assumption about.

1. [`grammar/Extract.lean`](../grammar/Extract.lean) walks every parser
   declaration of `Init`, `Std`, `Lean` and `Lake` and writes the skeleton
   of each one to `grammar/lean.grammar`: its tokens, nodes, category calls,
   guards, position scopes and precedences. It also reads from Lean what
   decides which parsers run: the tokens each parser of a category is
   indexed under, its priority, how the category treats an identifier, and
   the characters that make up an identifier. Nothing in that file is
   written by hand. See the [grammar format](../grammar/FORMAT.md#leangrammar)
   for how to find the whitespace-sensitive sites in the skeletons.
2. The frontend reports, with the syntax tree, the grammar Lean read each
   part of the module with: the token table and the parsers of each
   category. An import brings only part of the bundled grammar, and scoped
   syntax comes and goes with the namespaces a file opens. There is one
   grammar for the header, one for each command, and one for the syntax
   after each `open … in`, where Lean puts the scoped syntax of the opened
   namespaces in force for that syntax only. The frontend also gives the
   parser the options that the module's `set_option` commands set, as Lean
   does: a parser may look at them.
3. `src/obligations.rs` matches the module's syntax tree against the
   skeletons. Every guard on the path the parser took must still pass. Where
   the parser stopped, the guards in front of what it could have read next
   must still fail: an optional part left out, a repetition ended, an earlier
   alternative not taken, a trailing parser not applied at the end of a term.
4. Where Lean runs several parsers on the same text and keeps the one that
   reads furthest (the leading parsers of a category, and the trailing
   parsers at each step), a parser that lost must not come to read as far.
   `src/obligations/continuation.rs` follows each one across the tokens
   ahead as Lean would run it: through the category parsers it calls, with
   their precedences, their repetitions and the tokens forbidden to them.
   Each way it could go is kept with the guards it needs to pass and the
   guards it needs to fail. A way that reads past the winner, or ends level
   with it at no lower priority, becomes a clause: in every layout one of
   those guards comes out the other way. Only layouts that the rules allow
   matter, so a guard the winner needed is taken to pass, and a guard that
   stopped the winner to fail.
5. `src/lexical.rs` adds clauses of the same form that keep neighbouring
   tokens and comments apart, and a line break after each line comment. It
   reads each token with the table of the grammar in force there. Lean
   reads the longest entry of that table, which may run across several
   tokens, as `+1]` does inside `namespace Int`: one of the gaps it runs
   across must then keep its whitespace.

The derivation refuses what it cannot explain. If a parser that lost could
read as far as the winner whatever the layout, Lean stopped it for a reason
the skeletons do not show, and nothing then says which layouts are safe. The
clause added has no atom, so no layout satisfies it and the file is refused.
A combinator the extractor does not know has the same effect.

The same holds wherever a parser being followed leaves what the grammar data
and the tree can tell:

- It reads a token that Lean read with another grammar, where its own token
  table could make another token of the text. That happens across a command
  that opens a namespace, and at the edges of an `open … in`.
- It passes an `open … in` itself. What follows is read with a grammar that
  depends on the namespaces opened on that way.
- It meets the `$` of an antiquotation anywhere but at the start of a
  category parser (see below).
- It passes a parser wrapped in `recover`, where Lean skips ahead after a
  failure instead of failing.

A module read with syntax in force that the grammar data does not describe
gets no rules at all, whether or not it uses that syntax: a parser the
derivation cannot follow could read anything under another layout.

What Lean reads can also depend on an option. The parsers of the bundled
libraries look at three. One chooses whether a quotation is parsed by the
compiled parsers or by interpreting their declarations, which are the same
parsers. The other two, `doc.verso` and `doc.verso.module`, make Lean read a
documentation comment as markup, relative to the column where the comment
opens, instead of as one piece of text. An option reaches the parser from a
`set_option` command, or from `set_option … in` for the syntax after it,
which may be a term. In core mode, a module in which a comment was read as
markup gets no rules and is refused. With `--ext verso`, the driver re-indents
each Verso comment verbatim for its fixed layout column (falling back to Lean's
`versoDocumentToString` only when verbatim re-indentation cannot preserve the
AST at that column), verifies exact `versoCommentBody` AST preservation by
reparsing at that column, and emits a `colIs` clause whenever the comment is
column-sensitive.

Following the parsers that lost is bounded. Where many ways stand at the same
token, they are followed on as one way that assumes only what they all
assume. That way stands for each of them, and the clauses it leads to ask for
more than theirs would, never for less. The steps are also counted against a
budget in proportion to the size of the module, and a file that exceeds it is
refused.

It also holds its account of the parser against what Lean did with the
input. The parser that read a node must be one that Lean runs at that token,
at a precedence that admits it. Each token must be one that the skeleton's
parser for it can read, with the grammar the frontend reports for it. Where
Lean left out an optional part or ended a repetition, the skeleton must allow
the parser to stop there. A disagreement means the account is wrong, and the
file is refused.

The clauses depend on the module's contents only, never on its whitespace.

### Antiquotations

Lean lets most parsers read an antiquotation such as `$x` in place of what
they normally read, inside a quotation or not, and treats an alternative
that produced one differently from any other. The extractor leaves the
wrappers that do this out of the skeletons. What they do depends on the
layout: `(a) % $n` is a remainder, and `(a)% $n` binds `n` to the closing
parenthesis. The rules close these ways instead of following them:

- Every antiquotation parser reads a `$` and then requires that no
  whitespace follows. A `$` that starts no antiquotation in the input keeps
  whitespace after it, so none can start there under another layout.
- After a symbol, `%$x` is an antiquotation unless whitespace precedes the
  `%`. Before the `$` of an antiquotation, a `%` keeps that whitespace.
- At the `$` of an antiquotation that the input has, what Lean does is known
  where a category parser starts: it tries the antiquotation parser of the
  category first, which is in the grammar data, and takes what that reads.
  The derivation follows it there. Anywhere else at that `$`, it gives up.
- After an alternative that read an antiquotation and nothing else, Lean
  runs the alternatives after it as well and prefers what reads further.
  They must fail before the `$`.

`json% {status: $state}` is certified on these terms. Syntax quotations are
refused by the formatter for other reasons.

### How the contract is tested

The formatter never parses its output. The tests do.

- `tests/ccf_corpus.rs` formats the 159 Lean files of a pinned `microsoft/CCF`
  snapshot. Lean must read each output as the input's syntax, tokens and
  comments, and formatting it again must change nothing.
- `tests/layout_rules.rs` checks the rules rather than the output:
  - Every candidate layout of every file is certified: about 240,000 clauses.
  - Lean reads candidate layouts drawn from all break choices, not only the
    one emitted: none taken, all taken, and random mixtures.
  - Separators are changed at random: tokens joined or separated, breaks
    added, forced, moved or removed, indentation from 0 to 12. A change is
    kept only if the rules still certify every candidate layout. Lean must
    then read layouts of the result as the input. A rejection would be a rule
    the derivation lacks.
  - The last two are repeated on a second corpus written by other hands:
    Lean's own sources, which ship with the toolchain. Of the 2,582 files of
    `Init`, `Std`, `Lake` and `Lean`, 2,106 are certified in core mode
    (581/667 in `Init`, 475/498 in `Std`, 137/166 in `Lake`, 913/1,251 in
    `Lean`) and 2,165 with `--ext verso` (618/667 in `Init`, 482/498 in
    `Std`, 144/166 in `Lake`, 921/1,251 in `Lean`); the rest use macros,
    syntax quotations, elaborators, or other unsupported constructs and are
    refused.
  - `verso_extension_preserves_parse_on_lean_verso_sources` additionally
    checks idempotence, exact AST preservation, and layout-rule mutation
    fuzzing across Lean's Verso-documented sources (`61/70` certified, `0`
    Verso refusals).
  - The rules are also tested on syntax the formatter does not lay out.
    They are derived for each of those 2,416 files that the frontend admits,
    whatever its syntax, and the mutations start from the file as it is
    written instead of from the formatter's layouts. 1,796 files get rules
    that their own layout meets. Most of the others declare syntax or run
    commands, which the frontend does not admit. The derivation gives up on
    some, as described above. A few get rules that ask for more than Lean
    does, and that their layout does not meet.
- `regression::lean_reads_mutated_layouts_the_rules_allow` runs the same
  mutation test on sources in this repository, as part of `cargo test`.

One mutation run over the CCF corpus at 2,500 attempts per file keeps about
60,000 changes and refuses about 28,000. Lean read all 795 layouts of the
result as the input, for each of six seeds. As a control, with the rules
switched off Lean reads none of the 795 layouts made the same way as the
input. On Lean's own sources at 400 attempts per file, a run keeps about
136,000 changes and refuses about 20,000, and Lean read all 13,404 layouts as
the input. Starting from those sources as they are
written, at 4,000 attempts per file, a run keeps about 800,000 changes and
refuses about 360,000, and Lean read all 8,980 layouts as the input, for each
of six seeds.

Six cases that an earlier derivation had wrong came to light on the way: three
in these tests, one in reading the grammar data, and two in the derivation's
check on itself. All are covered now, each with a regression test.

- `withPositionAfterLinebreak` in the `if` of `do` notation saves a position
  less often than its definition suggests, because of what an earlier failed
  alternative leaves on the parser's stack. The mutation test found it.
- `(. f)` applies `·` to `f`, and `(.f)` is a dotted identifier whose parser
  loses the longest match only because of the space. Reading the grammar
  data found it.
- `if let some x := f a then …` is also `if (let some x := f; a) then …`
  once `a` starts a line no further right than `let`. Lean then keeps both
  readings. Lean's own sources found it, in a candidate layout of
  `Init/System/Uri.lean`. The derivation then stopped following a parser
  that lost at the first term it called, taking it to fail there for a
  reason no layout changes. It now follows such a parser to the end, and
  refuses the file when it finds no reason.
- The body of a declaration is a term of the lowest precedence, unless it
  starts with `by`. The derivation took every body for the second kind, and
  so for a term of a precedence that admits no operator. Holding that
  against the operators Lean had read in such bodies found it.
- `{0}` is a set and cannot be a structure instance, because a field index
  does not start with `0`. The derivation let the parser of structure
  instances read the `0`, found no reason for it to lose, and refused the
  three files of the CCF corpus that have such a set.
- `rawIdent` reads an identifier from the text itself, without the token
  table, so that a keyword is an identifier to it. In
  `(if let some x := . then …)` the `.` stands for an argument, and
  `.then` without the space is a dotted identifier. The derivation took
  `rawIdent` to read what `ident` reads, which is no keyword. The mutation
  test on sources as they are written found it, in
  `Lean/Meta/Tactic/BVDecide/LRAT/Trim.lean`, with its second seed. `hexnum`
  reads raw text in the same way, and is treated likewise now.

Going through what the grammar data and the frontend leave out, against
Lean's source, found cases that no test had reached. They are covered in the
same way.

- After `open … in`, Lean reads with the scoped syntax of the opened
  namespaces in force. The grammar reported for the command did not have it,
  so those parsers and tokens were left out of account.
- Syntax in force that the grammar data does not describe was passed over
  among the parsers Lean runs. Such a parser can read anything.
- A token was read with the table of its command's grammar even where Lean
  had read it with another.
- Antiquotations change what is read, and by layout, as described above.
  Lean confirmed that `(a) % $n` and `(a)% $n` are different terms.
- `recover` and `checkStackTop` were taken to do nothing.
- With `doc.verso` set by `set_option … in` inside a term, a documentation
  comment is markup read relative to its column. It was taken for one
  token, whatever the layout.
- `r "x"` applies `r` to a string, and `r"x"` is a raw string literal.
  Nothing kept the two apart where the grammar asks for no whitespace, as
  between the binders of `fun`.

The test on sources as they are written also found a file on which following
the parsers that lost did not end: `Lean/Meta/Constructions/SparseCasesOn.lean`.
After a nested block that the winner had left, each token could go on the
block or be one more argument, and the ways doubled at every one. A guard
that stopped the winner is now known to fail for the parser followed, which
ends the block where the winner's ended, and the walk is bounded as described
above.

### What the contract still rests on

The derivation is a model of Lean's parser, and the contract says the model
is right. `GuardSemantics.lean` proves that for the guards. For the rest it
rests on reading Lean's source, and on the tests above.

The tests sample the layouts that the rules allow, and do not exhaust them.
The case of `rawIdent` above was found by a second seed after three runs
with the first had found nothing.

- **The combinators.** Each skeleton form stands for what its combinator
  does in `Lean/Parser/Basic.lean`: which failures a parser takes back
  (inside `atomic`, in a separator, inside `notFollowedBy`), which end a
  repetition, and how a longest match scores its candidates by position,
  success and priority.
- **The parser's stack.** `ws` and `noWs` read the whitespace after the
  last syntax on the parser's stack that is not an empty list, `linebreak`
  and `withPositionAfterLinebreak` after the syntax on top of it. The rules
  take that to be the whitespace before the next token. A test in
  `src/obligations.rs` follows every parser of the generated grammar and
  checks that it is, with one exception: the `if` of `do` notation, for
  which the clauses cover both positions the parser may have saved. A
  toolchain that adds another fails that test.
- **The tokenizer.** `src/lexical.rs` asks for whitespace wherever joining
  items could change what Lean reads, from three facts about its tokenizer:
  where a comment starts, that a symbol is the longest match in the token
  table in force, and how far an identifier or a number runs. The
  characters of identifiers are Lean's own, recorded in the grammar data.
  Whitespace ends a token: a test checks that no entry of the bundled token
  table has any in it.
- **Parsers that read text themselves.** `rawIdent`, `fieldIdx`, `hexnum`
  and `rawCh` read characters without the tokenizer and its table. The
  derivation says for each what it reads of a token, from Lean's source,
  and gives up where that is not the whole token.
- **The grammar in force.** The frontend reads it from the state Lean's
  parser reads it from. For the syntax after `open … in` it repeats what
  `Parser.withNamespaces` does. The derivation holds the report against the
  tree: each node must come from a parser in force where Lean read it, and
  each token from that grammar's table. A grammar is sent as the positions
  of its names in a list generated with the grammar data, and the formatter
  does not start unless both sides were built with the same list. The
  frontend works a grammar out once for each state of Lean's parser: it
  keeps the states it has seen in a module, and takes a state to be one of
  them only where it is the same object in memory.
- **Options.** That a bundled parser looks at no option but the three
  named above comes from reading Lean's source.
- **Antiquotations.** The rules for `$` rest on how Lean's antiquotation
  parsers are written, as described above. The formatter refuses syntax
  quotations and `macro`/`macro_rules` declarations, so antiquotations
  outside `json%` are exercised mainly by the test that takes Lean's sources
  as they are written.

The bundled grammar data covers the toolchain's bundled libraries and the
[compatibility syntax](../grammar/FORMAT.md#scope) that `--bundled-only`
can install. Additional syntax brought into scope by `--lean-path` / `--lake`
imports or in-file `mixfix`/`notation`/`syntax`/`syntax … := …`/`declare_syntax_cat`
declarations is extracted on demand by `bridge/Frontend.lean` and validated
against the same parser invariants; any grammar in force with a parser
missing a valid skeleton is refused.

The formatter reads a file as Lean does with default options and the options
the file sets. Options given on the command line or in a lakefile are not
seen. If `doc.verso` is set there, Lean reads the file's documentation
comments as markup and the formatter does not (unless the file enables it
and `--ext verso` is passed): its output is then outside what the contract
speaks of.

## Proof chain

`LayoutProofs.lean` proves the rule checker. `verified_sound`: when
`layout_core::verified` returns `true`, every clause has an atom that holds in
every candidate layout, with the meaning `LayoutRules.lean` gives it. The proof
follows the Rust function by function: bounds on the column of every item over
all layouts, the text between two items, and the scan that finds every place
the line of a token can start.

`CoverProofs.lean` proves `layout_core::cover_verified`: every candidate layout
of the unmodified `BoundaryRole` pieces is partitioned across the cover tree
into layouts inside `repaired`, layouts violating a necessary clause, or
layouts strictly outranked by the emitted optimum (via `ranked_core::verify`
and `breaks_strictly_worse`).

`CertifiedEmitter.lean` joins the parts. `certified_emitter_canonical` handles
the unmodified case and `certified_repaired_emitter_canonical` handles repaired
piece lists with a verified cover certificate.

`RankedProofs.lean` proves the extracted capped scalar transitions, exact edge
costs and successful certificate verification. `RankedOptimality.lean` proves
that a verified table determines the globally least preferred layout, including
the original break-order tie breaker and source-code component.
`RankedEmitter.lean` proves that the emitted scalar sequence and break flags
follow that table.

`CoreProofs.lean` proves the shared loops: maximum rendered size and exact
concatenation.

`RankBridge.lean` proves that the original specification's legacy
`String.splitOn "\n"` is exactly character-list splitting on LF.

`Conformance.lean` proves:

- The scalar scan computes exactly the specification's Unicode-scalar overflow
  and LF count, including LF inside preserved literals and comments.
- Zero violations are equivalent to choosing a preferred separator at every
  boundary.
- `gapsAt_complete` covers every such gap vector, and `renderList_glue`
  connects generated scalar output to the specification's module source.
- Layout ordinals strictly preserve the original unbounded `breakCode` order.
- A minimum admissible zero-violation layout is globally canonical, because
  any layout with a violation has a worse first rank component.

## What extraction needed

The pinned Aeneas backend has no model of string-pattern APIs, `Option::Try`,
`Vec::is_empty` or early returns from loops. The core uses explicit scalar
vectors, checked arithmetic, explicit `Option` matches and loop-local failure
state. No Cargo dependencies were added.

The exhaustive search that an earlier design fell back to is gone from the
formatter. It remains in `src/canonical_core.rs` as a test oracle for the
planner, and is neither extracted nor proved.

## Reproduce locally

| Component | Pin |
| --- | --- |
| Aeneas | `b434e6e83413c88a359dd15a2068885ccc4744c2` |
| Charon | `d8d7ce8db0d39b017f79d139ecf838134e22c14e` |
| Rust extraction toolchain | `nightly-2026-11-25` |
| Lean toolchain | `4.36.0` |

From the canolean checkout, point `AENEAS_HOME` at a checkout of the pinned
Aeneas revision with its matching Charon and Lean backend built:

```sh
export AENEAS_HOME=/absolute/path/to/aeneas
bash proofs/check.sh
lake build
lean grammar/Extract.lean && git diff --exit-code -- grammar
cargo test --offline --release -- --test-threads=1
```

`check.sh` checks the source checkout pins, runs Charon on the live Cargo
library with the Aeneas preset, runs Aeneas, rejects placeholder declarations,
compiles the specification and proofs with `-DwarningAsError=true`, replays
all 12 modules through `leanchecker`, and runs a kernel-level
`Lean.collectAxioms` gate over every declaration in those modules. Run
`lake build` and `Extract.lean` from the repository root as well.

`generated/provenance.txt` records the pins, extraction compiler version, and
SHA-256 hashes of the specification, Rust core, LLBC, generated Lean and tool
binaries.

CI runs `check.sh` against the Aeneas nightly release built from the pinned
revision and fails if the committed `llbc/` or `generated/` files differ from
its output. The LLBC holds the text of `src/lib.rs` and of the three core
modules, and `provenance.txt` the hashes of the specification and of
`src/ranked.rs` as well, so regenerate and commit them after a change to any
of these. CI also regenerates `grammar/` and fails on a difference. It runs
the tests of the contract on the CCF corpus and on every fifth file of Lean's
own sources.

The pinned Aeneas may print a conservative unknown-externals warning. The
generated core contains no external axioms. `check.sh` replays all 12 modules
through `leanchecker` and verifies via `Lean.collectAxioms` that every
declaration across them (including `certified_emitter_canonical`,
`certified_repaired_emitter_canonical`, `Layout.verified_sound` and
`Ranked.ranked_emitter_canonical`) depends only on:

```text
[propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, custom axiom, `native_decide`, or unchecked proof cast is
used.

## Trusted assumptions

The theorem is checked by Lean's kernel with the standard logical axioms listed
above. Applying it to a run of the formatter additionally trusts:

- `LayoutContract`, for the rules the formatter derives. This is the only
  assumption about what Lean's parser does with the output.
- The usual Charon/Aeneas translation, Rust and Lean compiler and runtime
  semantics, and Aeneas's standard-library models.
- The driver's interface: the frontend adapter that reads Lean's syntax tree
  of the input, the grammar in force for each part of it and the options the
  module sets, the role classifier, and the conversions between strings and
  scalars. Their fidelity is what `accepted`, `hprofile`, `hrules` and
  `hsource` state.

It does not verify memory allocation success or OS process and I/O behavior,
and it makes no elaboration or semantic-equivalence claim.

The specification is checked under the repository's Lean 4.36 toolchain
alongside the Aeneas backend and the formatter frontend. In bundled-only mode
the frontend refers to the bundled parser environment without the unresolved
project imports, not to the original Lake project context.
