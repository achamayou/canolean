import Lean.Syntax

/-!
# Canonical Lean source: a declarative specification

`Valid frontend stx` says that a complete `Lean.Syntax` module carries canonical
source text. It is a proposition, not an executable formatter or validity checker.

The explicit frontend model supplies environment-aware parsing/tokenization and
source-independent grammatical boundary roles. Its parsing relation must describe
the actual sequential frontend, including syntax-changing commands, with original
source information retained. Boundary roles are grammar facts, not formatting
decisions inferred from the input's whitespace.

Everything after that boundary is defined here: layout-free identity, comment
preservation, preferred whitespace, ranking, and canonical validity. Existence and
uniqueness are proved relative to the model, not asserted as properties of Lean's
unformalized frontend. No elaboration/semantic-equivalence claim is made.

Uses only Lean's bundled libraries. Checked with Lean 4.36.0.
-/

namespace CanonicalLeanSource

inductive SyntaxShape where
  | missing
  | atom (value : String)
  | ident (raw : String) (value : Lean.Name) (preresolved : List Lean.Syntax.Preresolved)
  | node (kind : Lean.SyntaxNodeKind) (children : Array SyntaxShape)

def shape : Lean.Syntax → SyntaxShape
  | .missing => .missing
  | .atom _ value => .atom value
  | .ident _ raw value preresolved => .ident raw.toString value preresolved
  | .node _ kind children => .node kind (children.map shape)

inductive ItemKind where
  | token
  | lineComment
  | blockComment
deriving DecidableEq, BEq

/-- Exact source lexemes. Documentation comments are syntax tokens, not trivia items. -/
structure Item where
  kind : ItemKind
  text : String

structure Fragment where
  before : String
  item : Item

structure Module where
  stx : Lean.Syntax
  fragments : List Fragment
  trailing : String

structure Contents where
  tree : SyntaxShape
  items : List Item

def Module.source (m : Module) : String := m.fragments.foldr (fun f rest => f.before ++
  f.item.text ++ rest) m.trailing

/-- Item order preserves each comment's token gap, without preserving its layout. -/
def Module.contents (m : Module) : Contents := ⟨shape m.stx, m.fragments.map (·.item)⟩

def Module.gaps (m : Module) : List String := m.fragments.map (·.before) ++ [m.trailing]

theorem Module.gaps_length (m : Module) : m.gaps.length = m.contents.items.length + 1 := by
  simp [Module.gaps, Module.contents]

def IsModule : Lean.Syntax → Prop
  | .node _ kind children => kind = `Lean.Parser.Module.module ∧ children.size = 2
  | _ => False

/-!
## Vanilla layout profile

All columns are Unicode-scalar counts. Blocks add two spaces; wrapped declaration
headers add four. Namespace/section commands do not introduce a block indentation.

Grammar-role assignment uses:
* `tight` inside (), [], angle brackets, binder braces, projections, and unary prefixes;
* `attached` around nonbreaking separators and before attached by/do/calc introducers;
* `flow` between arguments/items and after commas, semicolons, or infix operators;
* `header` at declaration-header continuation boundaries;
* `block` after by/do/calc and before indented bodies, fields, and alternatives;
* `peer` between statements/tactics at an existing block's indentation.

Ordinary same-line boundaries use one space, including record-brace interiors and
boundaries next to comments. Unknown syntax uses generic roles; parsing fidelity
takes precedence over this profile. Indentation bases are logical syntax-layout
bases, never original source columns.
-/

inductive BoundaryRole where
  | fileStart
  | fileEnd
  | command
  | importCommand
  | documentation
  | tight
  | attached
  | flow (base : Nat)
  | header (base : Nat)
  | block (base : Nat)
  | peer (base : Nat)

private def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

def BoundaryRole.separators (empty : Bool) : BoundaryRole → List String
  | .fileStart => [""]
  | .fileEnd => [if empty then "" else "\n"]
  | .command => ["\n\n"]
  | .importCommand | .documentation => ["\n"]
  | .tight => [""]
  | .attached => [" "]
  | .flow base => [" ", "\n" ++ spaces (base + 2)]
  | .header base => [" ", "\n" ++ spaces (base + 4)]
  | .block base => ["\n" ++ spaces (base + 2)]
  | .peer base => ["\n" ++ spaces base]

structure Frontend where
  /--
  Actual parsing and lossless tokenization of `m.source`: its complete module
  syntax is `m.stx`, code items correspond to syntax leaves, ordinary comments
  are classified without rewriting them, and gaps contain only layout trivia.
  The context/toolchain and all grammar-affecting execution are fixed.
  -/
  parses : Module → Prop
  deterministic : ∀ a b, parses a → parses b → a.source = b.source → a = b
  /-- Grammatical roles, determined exclusively by normalized contents. -/
  role : (contents : Contents) → Fin (contents.items.length + 1) → BoundaryRole

def Accepted (frontend : Frontend) (m : Module) : Prop := IsModule m.stx ∧ frontend.parses m ∧
  m.stx.reprint = some m.source

def Realizable (frontend : Frontend) (contents : Contents) : Prop := ∃ m, Accepted frontend m ∧
  m.contents = contents

/--
One violation per boundary whose whitespace is not a preferred separator.
Line-comment termination and all other parsing constraints are also enforced
by `Accepted`; a custom grammar may require a nonpreferred separator.
-/
def violations (frontend : Frontend) (m : Module) : Nat :=
  let roles := List.ofFn (frontend.role m.contents)
  let empty := m.contents.items.isEmpty
  ((roles.zip m.gaps).filter fun (role, gap) => !(role.separators empty).contains gap).length

def overflow (source : String) : Nat := ((source.splitOn "\n").map fun line => line.length -
  100).sum

def linefeeds (source : String) : Nat := (source.toList.filter (· == '\n')).length

/-- Fixed-length, big-endian boundary bit vector: no break = 0, break = 1. -/
def breakCode (m : Module) : Nat := m.gaps.foldl (fun n gap => 2 * n + if gap.contains '\n' then 1
  else 0) 0

/--
Bijective base 256, least-significant byte first. Reversing the input gives
shortlex byte order: first byte length, then unsigned lexicographic byte order.
-/
private def encodeBytes : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 1 + 256 * encodeBytes bs

def sourceCode (source : String) : Nat := encodeBytes source.toUTF8.data.toList.reverse

/-- Equivalent to (violations, overflow, LF count, break vector, byte length, bytes). -/
abbrev Rank := Nat × Nat × Nat × Nat × Nat

@[instance_reducible]
private def rankOrder : WellFoundedRelation Rank := inferInstance

def rank (frontend : Frontend) (m : Module) : Rank := (violations frontend m, overflow m.source,
  linefeeds m.source, breakCode m, sourceCode m.source)

def Better (frontend : Frontend) (a b : Module) : Prop := rankOrder.rel (rank frontend a) (rank
  frontend b)

def Canonical (frontend : Frontend) (m : Module) : Prop := Accepted frontend m ∧ ∀ other, Accepted
  frontend other → other.contents = m.contents → ¬ Better frontend other m

def CanonicalSource (frontend : Frontend) (contents : Contents) (source : String) : Prop := ∃ m,
  m.contents = contents ∧ m.source = source ∧ Canonical frontend m

/-- Validity of a module's actual source, not merely existence of some rendering. -/
def Valid (frontend : Frontend) (stx : Lean.Syntax) : Prop := ∃ m, m.stx = stx ∧ Canonical frontend
  m

/-! ## Existence and uniqueness -/

private theorem encodeBytes_injective (xs ys : List UInt8) (h : encodeBytes xs = encodeBytes ys) :
    xs = ys := by
  induction xs generalizing ys with
    | nil =>
      cases ys with
        | nil =>
          rfl
        | cons y ys =>
          simp only [encodeBytes] at h;
          omega
    | cons x xs ih =>
      cases ys with
        | nil =>
          simp only [encodeBytes] at h;
          omega
        | cons y ys =>
          have hx := x.toNat_lt_size
          have hy := y.toNat_lt_size
          change x.toNat < 256 at hx
          change y.toNat < 256 at hy
          simp only [encodeBytes] at h
          have heads : x.toNat = y.toNat := by
            omega
          have tails : encodeBytes xs = encodeBytes ys := by
            omega
          have head := UInt8.toNat_inj.mp heads
          subst y
          rw [ih ys tails]

private theorem sourceCode_injective {a b : String} (h : sourceCode a = sourceCode b) : a = b := by
  have bytes := encodeBytes_injective _ _ h
  have bytes' : a.toUTF8.data.toList = b.toUTF8.data.toList := List.reverse_inj.mp bytes
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  exact Array.toList_inj.mp bytes'

private theorem nat_eq_of_incomparable (a b : Nat) (hab : ¬ a < b) (hba : ¬ b < a) : a = b := by
  omega

private theorem natProd_eq_of_incomparable {β : Type} {r : β → β → Prop} (tail : ∀ a b, ¬ r a b →
    ¬ r b a → a = b) (a b : Nat × β) (hab : ¬ Prod.Lex Nat.lt r a b) (hba : ¬ Prod.Lex Nat.lt r b
    a) : a = b := by
  rcases a with ⟨a, x⟩
  rcases b with ⟨b, y⟩
  have heads : a = b := nat_eq_of_incomparable a b (fun h => hab (.left _ _ h)) (fun h => hba (.left
    _ _ h))
  subst b
  have tails : x = y := tail x y (fun h => hab (.right _ h)) (fun h => hba (.right _ h))
  exact congrArg (Prod.mk a) tails

private theorem rank_eq_of_incomparable (a b : Rank) (hab : ¬ rankOrder.rel a b) (hba :
    ¬ rankOrder.rel b a) : a = b := natProd_eq_of_incomparable (natProd_eq_of_incomparable
  (natProd_eq_of_incomparable (natProd_eq_of_incomparable nat_eq_of_incomparable))) a b hab hba

private theorem exists_minimal {α : Type} {r : α → α → Prop} (wf : WellFounded r) (P : α → Prop)
    (nonempty : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → ¬ r b a := by
  classical
    apply Classical.byContradiction
    intro noMinimum
    have descending : ∀ a, P a → ∃ b, P b ∧ r b a := by
      intro a ha
      apply Classical.byContradiction
      intro noPredecessor
      apply noMinimum
      refine ⟨a, ha, ?_⟩
      intro b hb hba
      exact noPredecessor ⟨b, hb, hba⟩
    have impossible : ∀ a, P a → False := by
      intro a
      induction a using wf.induction with
        | h a ih =>
          intro ha
          obtain ⟨b, hb, hba⟩ := descending a ha
          exact ih b hba hb
    obtain ⟨a, ha⟩ := nonempty
    exact impossible a ha

theorem exists_canonical (frontend : Frontend) (contents : Contents) (realizable : Realizable
    frontend contents) : ∃ m, m.contents = contents ∧ Canonical frontend m := by
  classical
    let P : Rank → Prop := fun r => ∃ m, Accepted frontend m ∧ m.contents = contents ∧ rank frontend
      m = r
    obtain ⟨original, accepted, identity⟩ := realizable
    have nonempty : ∃ r, P r := ⟨rank frontend original, original, accepted, identity, rfl⟩
    obtain ⟨r, ⟨m, hm, ht, hr⟩, minimal⟩ := exists_minimal rankOrder.wf P nonempty
    refine ⟨m, ht, hm, ?_⟩
    intro other ho he
    have inSet : P (rank frontend other) := ⟨other, ho, he.trans ht, rfl⟩
    simpa only [Better, hr] using minimal (rank frontend other) inSet

theorem canonical_source_unique (frontend : Frontend) {a b : Module} (ha : Canonical frontend a)
    (hb : Canonical frontend b) (same : a.contents = b.contents) : a.source = b.source := by
  have equalRank := rank_eq_of_incomparable (rank frontend a) (rank frontend b) (hb.2 a ha.1 same)
    (ha.2 b hb.1 same.symm)
  apply sourceCode_injective
  exact congrArg (fun r : Rank => r.2.2.2.2) equalRank

theorem canonical_reparse (frontend : Frontend) {a b : Module} (ha : Canonical frontend a) (hb :
    Accepted frontend b) (same : a.source = b.source) : Canonical frontend b := by
  have equal := frontend.deterministic a b ha.1.2.1 hb.2.1 same
  exact equal ▸ ha

theorem exists_unique_canonical_source (frontend : Frontend) (contents : Contents) (realizable :
    Realizable frontend contents) : ∃ source, CanonicalSource frontend contents source ∧ ∀ other,
    CanonicalSource frontend contents other → other = source := by
  obtain ⟨m, hm, canonical⟩ := exists_canonical frontend contents realizable
  refine ⟨m.source, ⟨m, hm, rfl, canonical⟩, ?_⟩
  intro other ⟨n, hn, source, canonical'⟩
  have same := canonical_source_unique frontend canonical' canonical (hn.trans hm.symm)
  exact source.symm.trans same

theorem valid_is_module (frontend : Frontend) {stx : Lean.Syntax} (valid : Valid frontend stx) :
    IsModule stx := by
  obtain ⟨m, rfl, canonical⟩ := valid
  exact canonical.1.1

theorem valid_reprints (frontend : Frontend) {stx : Lean.Syntax} (valid : Valid frontend stx) :
    ∃ source, stx.reprint = some source := by
  obtain ⟨m, rfl, canonical⟩ := valid
  exact ⟨m.source, canonical.1.2.2⟩

end CanonicalLeanSource
