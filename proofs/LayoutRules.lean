import Canolean.CanonicalLeanSource

/-!
# Layout rules

Lean's parser reads whitespace in a small number of ways: whether the text
between two tokens is empty, whether it has a line break, and how the column or
line of a token compares with a saved position. A *clause* constrains those
readings. The clauses of a module are derived from Lean's grammar (`grammar/`
and `src/obligations.rs`), and the formatter emits a layout only when every
candidate layout satisfies them.

This file gives the clauses their meaning on source text and states the one
assumption about Lean's parser that the formatter relies on. It defines no
formatter and proves nothing about the parser.
-/

namespace CanonicalLeanSource.Layout

/-- The whitespace checks of `Lean.Parser`. -/
inductive Guard where
  /-- `checkWsBefore`: the text since the previous token is not empty. -/
  | ws
  /-- `checkNoWsBefore`: the text since the previous token is empty. -/
  | noWs
  /-- `checkLinebreakBefore`: the text since the previous token has a line feed. -/
  | linebreak
  /-- `checkColGt`: the token starts to the right of the saved position. -/
  | colGt
  /-- `checkColGe`: the token starts at or to the right of the saved position. -/
  | colGe
  /-- `checkColEq`: the token starts in the column of the saved position. -/
  | colEq
  /-- `checkLineEq`: the token starts on the line of the saved position. -/
  | lineEq
  /-- Absolute column guard (used by column-sensitive extensions): the token
      starts at the column given by `anchor`. -/
  | colIs

/--
`guard`, evaluated before item `token`, has the truth value `expect`. Items are
the tokens and comments of the module in source order, numbered from zero; the
number of items stands for the end of the file.

`ws`, `noWs` and `linebreak` read the text between item `anchor` and item
`token`. Without an anchor nothing precedes the token, and Lean's checks fail.

The other guards compare where item `token` starts with where item `anchor`
starts, which is the saved position. Without an anchor no position is saved,
and Lean's checks pass. `withPositionAfterLinebreak` saves a position only
after a line break: with `afterBreak`, the atom speaks only of the layouts
whose whitespace just before the anchor has a line feed.
-/
structure Atom where
  guard : Guard
  token : Nat
  anchor : Option Nat
  expect : Bool
  afterBreak : Bool

/-- A clause holds when one of its atoms does. -/
abbrev Clause := List Atom

/-- What the checks can see of a text: for each scalar, whether it is a line feed. -/
abbrev Feeds := List Bool

def feeds (text : String) : Feeds :=
  text.toList.map (· == '\n')

structure Position where
  line : Nat
  column : Nat

/-- Columns count Unicode scalars from the last line feed. -/
def Position.advance (p : Position) (text : Feeds) : Position :=
  text.foldl (fun p lf => if lf then ⟨p.line + 1, 0⟩ else ⟨p.line, p.column + 1⟩) p

/-- A source text as the checks see it. -/
structure Layout where
  /-- The whitespace before item `i`. After the last item it is the whitespace
      that ends the file. -/
  gap : Nat → Feeds
  /-- Item `i`. -/
  item : Nat → Feeds

/-- The text from the start of the file to the start of item `j`. -/
def Layout.before (l : Layout) : Nat → Feeds
  | 0 => l.gap 0
  | j + 1 => l.before j ++ l.item j ++ l.gap (j + 1)

/-- Where item `j` starts. -/
def Layout.start (l : Layout) (j : Nat) : Position :=
  (⟨0, 0⟩ : Position).advance (l.before j)

/-- The text from the end of item `i` to the start of a later item `j`. -/
def Layout.between (l : Layout) (i : Nat) : Nat → Feeds
  | 0 => []
  | j + 1 =>
      if j < i then []
      else if j = i then l.gap (j + 1)
      else l.between i j ++ l.item j ++ l.gap (j + 1)

/-- The guard of the atom as Lean evaluates it on this text. -/
def Atom.eval (l : Layout) (a : Atom) : Bool :=
  match a.guard, a.anchor with
  | .ws, some i => !(l.between i a.token).isEmpty
  | .noWs, some i => (l.between i a.token).isEmpty
  | .linebreak, some i => (l.between i a.token).contains true
  | .ws, none | .noWs, none | .linebreak, none => false
  | .colGt, some i => decide ((l.start i).column < (l.start a.token).column)
  | .colGe, some i => decide ((l.start i).column ≤ (l.start a.token).column)
  | .colEq, some i => decide ((l.start i).column = (l.start a.token).column)
  | .lineEq, some i => decide ((l.start i).line = (l.start a.token).line)
  | .colGt, none | .colGe, none | .colEq, none | .lineEq, none => true
  | .colIs, some col => decide ((l.start a.token).column = col)
  | .colIs, none => false

/-- Whether the atom speaks of this text. -/
def Atom.concerns (l : Layout) (a : Atom) : Bool :=
  match a.afterBreak, a.anchor with
  | true, some i => (l.gap i).contains true
  | _, _ => true

def Atom.holds (l : Layout) (a : Atom) : Prop :=
  a.concerns l = true → a.eval l = a.expect

/-- The source made of these gaps and items. -/
def layout (gaps : List String) (items : List Item) : Layout where
  gap i := feeds (gaps.getD i "")
  item i := feeds ((items[i]?.map (·.text)).getD "")

def satisfies (gaps : List String) (items : List Item) (clauses : List Clause) : Prop :=
  ∀ clause ∈ clauses, ∃ atom ∈ clause, atom.holds (layout gaps items)

/-- Spaces and line feeds only. -/
def blank (gap : String) : Prop :=
  ∀ c ∈ gap.toList, c = ' ' ∨ c = '\n'

/--
The assumption about Lean's parser. `rules` gives the clauses of a module; they
depend on its contents only. If Lean accepts a module, it accepts the same
items under any other blank whitespace that satisfies the module's clauses, and
reads the same syntax.

Nothing here is proved about Lean. The clauses are derived from its parser
definitions, and this statement is tested against the real parser.
-/
def LayoutContract (frontend : Frontend) (rules : Contents → List Clause) : Prop :=
  ∀ m gaps, Accepted frontend m → gaps.length = m.gaps.length →
    (∀ gap ∈ gaps, blank gap) →
    satisfies gaps m.contents.items (rules m.contents) →
    ∃ m', Accepted frontend m' ∧ m'.contents = m.contents ∧ m'.gaps = gaps

/--
The converse contract for necessary rules: if Lean accepts a module `m'` with
the same contents as `m`, its gaps satisfy every clause in `necessary m.contents`.
-/
def NecessaryContract (frontend : Frontend) (necessary : Contents → List Clause) : Prop :=
  ∀ m m', Accepted frontend m → Accepted frontend m' → m'.contents = m.contents →
    satisfies m'.gaps m.contents.items (necessary m.contents)

end CanonicalLeanSource.Layout
