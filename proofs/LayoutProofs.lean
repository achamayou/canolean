import CoreProofs
import LayoutRules

/-!
# The layout decision procedure is sound

`layout_core::verified` returns `true` only if every clause holds in every
candidate layout. The clauses' meaning is the one given in `LayoutRules.lean`;
the functions proved here are the Rust ones, extracted by Aeneas.
-/

open Aeneas Aeneas.Std Result WP
open Aeneas.Std.alloc.vec
open canolean canonical_core layout_core
open CanonicalLeanSource.Layout

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace CanonicalProof.Layout

/-! ## Text -/

/-- Scalars after the last line feed, if the text has one. -/
def tailOf : Feeds → Option Nat
  | [] => none
  | lf :: rest =>
      match tailOf rest with
      | some width => some width
      | none => if lf then some rest.length else none

theorem tailOf_append (a b : Feeds) :
    tailOf (a ++ b) = (tailOf b).or ((tailOf a).map (· + b.length)) := by
  induction a with
  | nil => cases h : tailOf b <;> simp [tailOf, h]
  | cons lf rest ih =>
      simp only [List.cons_append, tailOf, ih]
      cases hb : tailOf b <;> cases hr : tailOf rest <;> simp

theorem tailOf_none_iff (s : Feeds) : tailOf s = none ↔ true ∉ s := by
  induction s with
  | nil => simp [tailOf]
  | cons lf rest ih =>
      simp only [tailOf, List.mem_cons, not_or]
      cases hr : tailOf rest with
      | none => cases lf <;> simp_all
      | some w => simp_all

/-- The column after `text` when it starts at column `c`. -/
def colAfter (c : Nat) (text : Feeds) : Nat :=
  (tailOf text).getD (c + text.length)

theorem colAfter_mono {a b : Nat} (h : a ≤ b) (text : Feeds) :
    colAfter a text ≤ colAfter b text := by
  unfold colAfter
  cases tailOf text <;> simp
  omega

theorem advance_append (p : Position) (a b : Feeds) :
    p.advance (a ++ b) = (p.advance a).advance b := by
  simp [Position.advance, List.foldl_append]

theorem advance_column (p : Position) (s : Feeds) :
    (p.advance s).column = colAfter p.column s := by
  induction s generalizing p with
  | nil => simp [Position.advance, colAfter, tailOf]
  | cons lf rest ih =>
      have hstep : p.advance (lf :: rest) =
          (if lf then ⟨p.line + 1, 0⟩ else ⟨p.line, p.column + 1⟩ : Position).advance rest := by
        simp [Position.advance]
      rw [hstep, ih]
      simp only [colAfter, tailOf]
      cases hr : tailOf rest with
      | some w => simp
      | none =>
          cases lf <;> simp
          omega

theorem advance_line (p : Position) (s : Feeds) :
    (p.advance s).line = p.line + s.count true := by
  induction s generalizing p with
  | nil => simp [Position.advance]
  | cons lf rest ih =>
      have hstep : p.advance (lf :: rest) =
          (if lf then ⟨p.line + 1, 0⟩ else ⟨p.line, p.column + 1⟩ : Position).advance rest := by
        simp [Position.advance]
      rw [hstep, ih]
      cases lf <;> simp
      omega

theorem count_eq_zero_iff (s : Feeds) : s.count true = 0 ↔ tailOf s = none := by
  rw [tailOf_none_iff, List.count_eq_zero]

/-! ## Layouts -/

/-- The text from the start of item `i` to the start of item `i + d`. -/
def span (l : Layout) (i : Nat) : Nat → Feeds
  | 0 => []
  | d + 1 => span l i d ++ l.item (i + d) ++ l.gap (i + d + 1)

theorem before_add (l : Layout) (i d : Nat) :
    l.before (i + d) = l.before i ++ span l i d := by
  induction d with
  | zero => simp [span]
  | succ d ih =>
      rw [← Nat.add_assoc, Layout.before, ih, span]
      simp [List.append_assoc]

theorem start_add (l : Layout) (i d : Nat) :
    l.start (i + d) = (l.start i).advance (span l i d) := by
  simp [Layout.start, before_add, advance_append]

theorem span_add (l : Layout) (i a b : Nat) :
    span l i (a + b) = span l i a ++ span l (i + a) b := by
  induction b with
  | zero => simp [span]
  | succ b ih =>
      rw [← Nat.add_assoc, span, ih, span]
      simp [List.append_assoc, Nat.add_assoc]

theorem span_one (l : Layout) (i : Nat) : span l i 1 = l.item i ++ l.gap (i + 1) := by
  simp [span]

/-- The text from an item to the token, cut at an item in between. -/
theorem span_split (l : Layout) {i k j : Nat} (hik : i < k) (hkj : k ≤ j) :
    span l i (j - i) =
      span l i (k - 1 - i) ++ (l.item (k - 1) ++ l.gap k ++ span l k (j - k)) := by
  have h₁ : j - i = (k - 1 - i) + (1 + (j - k)) := by omega
  have h₂ : i + (k - 1 - i) = k - 1 := by omega
  have h₃ : k - 1 + 1 = k := by omega
  rw [h₁, span_add, span_add, span_one, h₂, h₃]

/-- What the text between two items is made of. -/
theorem mem_between (l : Layout) (i j : Nat) (x : Bool) :
    x ∈ l.between i j ↔
      ∃ k, i < k ∧ k ≤ j ∧ (x ∈ l.gap k ∨ (k < j ∧ x ∈ l.item k)) := by
  induction j with
  | zero => simp [Layout.between]
  | succ j ih =>
      rw [Layout.between]
      by_cases h₁ : j < i
      · simp only [h₁, ↓reduceIte, List.not_mem_nil, false_iff]
        rintro ⟨k, hk, hkj, _⟩
        omega
      by_cases h₂ : j = i
      · subst h₂
        simp only [Nat.lt_irrefl, ↓reduceIte]
        constructor
        · intro hx
          exact ⟨j + 1, by omega, by omega, .inl hx⟩
        · rintro ⟨k, hk, hkj, hx | ⟨hlt, _⟩⟩
          · have : k = j + 1 := by omega
            subst this
            exact hx
          · omega
      simp only [h₁, h₂, ↓reduceIte, List.mem_append, ih]
      constructor
      · rintro ((⟨k, hk, hkj, hx | ⟨hlt, hx⟩⟩ | hx) | hx)
        · exact ⟨k, hk, by omega, .inl hx⟩
        · exact ⟨k, hk, by omega, .inr ⟨by omega, hx⟩⟩
        · exact ⟨j, by omega, by omega, .inr ⟨by omega, hx⟩⟩
        · exact ⟨j + 1, by omega, by omega, .inl hx⟩
      · rintro ⟨k, hk, hkj, hx | ⟨hlt, hx⟩⟩
        · by_cases hk' : k = j + 1
          · subst hk'
            exact .inr hx
          · exact .inl (.inl ⟨k, hk, by omega, .inl hx⟩)
        · by_cases hk' : k = j
          · subst hk'
            exact .inl (.inr hx)
          · exact .inl (.inl ⟨k, hk, by omega, .inr ⟨by omega, hx⟩⟩)

/-- Where an item starts, by the recurrence the checker follows: the column
    at which the text before the gap of item `i` ends. -/
def endCol (l : Layout) : Nat → Nat
  | 0 => 0
  | i + 1 => colAfter (colAfter (endCol l i) (l.gap i)) (l.item i)

theorem start_column (l : Layout) (i : Nat) :
    (l.start i).column = colAfter (endCol l i) (l.gap i) := by
  induction i with
  | zero => simp [Layout.start, Layout.before, advance_column, endCol]
  | succ i ih =>
      have h : l.start (i + 1) = ((l.start i).advance (l.item i)).advance (l.gap (i + 1)) := by
        simp [Layout.start, Layout.before, advance_append]
      rw [h, advance_column, advance_column, ih, endCol]

/-- An item that follows a line feed in its gap starts where the gap ends. -/
theorem start_column_broken (l : Layout) (i w : Nat) (h : tailOf (l.gap i) = some w) :
    (l.start i).column = w := by
  simp [start_column, colAfter, h]

/-! ## The positional guards on one layout -/

/-- The guard when the token is at `column`, on a later line than the anchor
    at column `c`. -/
def laterEval (guard : layout_core.Guard) (c column : Nat) : Bool :=
  match guard with
  | .ColGt => decide (c < column)
  | .ColGe => decide (c ≤ column)
  | .ColEq => decide (c = column)
  | _ => false

/-- The guard when the token is `width` scalars to the right of the anchor,
    on its line. -/
def inlineEval (guard : layout_core.Guard) (width : Nat) : Bool :=
  match guard with
  | .ColGt => decide (width ≠ 0)
  | .ColEq => decide (width = 0)
  | .ColGe | .LineEq => true
  | _ => false

/-- The guard when the anchor is at column `c` and `text` runs from the
    anchor to the token. -/
def posEval (guard : layout_core.Guard) (c : Nat) (text : Feeds) : Bool :=
  match tailOf text with
  | some column => laterEval guard c column
  | none => inlineEval guard text.length

/-- The state of the scan for the token's line: either the guard is already
    known to have its value, or the text from item `index` to the token is
    `width` scalars on one line. -/
def Scan (l : Layout) (guard : layout_core.Guard) (expect : Bool) (c i j index width : Nat) :
    Prop :=
  posEval guard c (span l i (j - i)) = expect ∨
    (tailOf (span l index (j - index)) = none ∧ (span l index (j - index)).length = width)

/-- What the scan has established when it stops (`scanning = false`) or
    moves on to `index`. -/
def Reached (l : Layout) (guard : layout_core.Guard) (expect : Bool) (c i j : Nat)
    (scanning : Bool) (index width : Nat) : Prop :=
  if scanning then Scan l guard expect c i j index width
  else posEval guard c (span l i (j - i)) = expect

theorem scan_break {l : Layout} {guard : layout_core.Guard} {expect : Bool}
    {c i j index width : Nat} (hi : i < index) (hj : index ≤ j)
    (h : Scan l guard expect c i j index width) (w : Nat)
    (hw : tailOf (l.gap index) = some w)
    (hplaced : laterEval guard c (w + width) = expect) :
    posEval guard c (span l i (j - i)) = expect := by
  rcases h with h | ⟨hnone, hlen⟩
  · exact h
  · rw [span_split l hi hj, posEval]
    simp only [tailOf_append, hnone, hw, Option.none_or, Option.some_or, Option.map_some, hlen]
    exact hplaced

theorem scan_item {l : Layout} {guard : layout_core.Guard} {expect : Bool}
    {c i j index width : Nat} (hi : i < index) (hj : index ≤ j)
    (h : Scan l guard expect c i j index width)
    (hgap : tailOf (l.gap index) = none) (w : Nat)
    (hw : tailOf (l.item (index - 1)) = some w)
    (hplaced : laterEval guard c (w + (width + (l.gap index).length)) = expect) :
    posEval guard c (span l i (j - i)) = expect := by
  rcases h with h | ⟨hnone, hlen⟩
  · exact h
  · rw [span_split l hi hj, posEval]
    simp only [tailOf_append, hnone, hgap, hw, Option.none_or, Option.some_or, Option.map_some,
      hlen]
    rw [← hplaced]
    congr 1
    omega

theorem scan_next {l : Layout} {guard : layout_core.Guard} {expect : Bool}
    {c i j index width : Nat} (hi : i < index) (hj : index ≤ j)
    (h : Scan l guard expect c i j index width)
    (hgap : tailOf (l.gap index) = none)
    (hitem : tailOf (l.item (index - 1)) = none) :
    Scan l guard expect c i j (index - 1)
      (width + (l.gap index).length + (l.item (index - 1)).length) := by
  rcases h with h | ⟨hnone, hlen⟩
  · exact .inl h
  · right
    have hs : span l (index - 1) (j - (index - 1)) =
        l.item (index - 1) ++ l.gap index ++ span l index (j - index) := by
      have h := span_split l (i := index - 1) (k := index) (j := j) (by omega) hj
      simpa [span] using h
    rw [hs]
    simp only [tailOf_append, hnone, hgap, hitem, Option.none_or, Option.map_none,
      List.length_append, hlen]
    exact ⟨trivial, by omega⟩

theorem scan_end {l : Layout} {guard : layout_core.Guard} {expect : Bool}
    {c i j width : Nat} (h : Scan l guard expect c i j i width)
    (hinline : inlineEval guard width = expect) :
    posEval guard c (span l i (j - i)) = expect := by
  rcases h with h | ⟨hnone, hlen⟩
  · exact h
  · rw [posEval, hnone, hlen]
    exact hinline

/-! ## The Rust data as layouts -/

/-- What the checks can see of the scalars of a text. -/
def lfs (text : List U32) : Feeds := text.map (· == 10#u32)

@[simp]
theorem lfs_length (text : List U32) : (lfs text).length = text.length := by
  simp [lfs]

theorem tailOf_lfs_cons (c : U32) (rest : List U32) :
    tailOf (lfs (c :: rest)) =
      (tailOf (lfs rest)).or (if c = 10#u32 then some rest.length else none) := by
  simp only [lfs, List.map_cons, tailOf, List.length_map]
  cases tailOf (List.map (fun x => x == 10#u32) rest) <;> simp

/-- `s` is one of the separators of the piece. -/
def Opt (p : Piece) (s : Feeds) : Prop :=
  s = lfs p.flat.val ∨ ∃ b, p.broken = some b ∧ s = lfs b.val

/-- `l` is one of the candidate layouts: every item is its piece's, after one
    of the piece's separators. -/
def Candidate (pieces : List Piece) (l : Layout) : Prop :=
  ∀ i (h : i < pieces.length), l.item i = lfs pieces[i].item.val ∧ Opt pieces[i] (l.gap i)

/-- `limits` bounds the column at which every item starts, in every candidate
    layout. -/
def Bounds (pieces : List Piece) (limits : List Columns) : Prop :=
  limits.length = pieces.length ∧
    ∀ l, Candidate pieces l → ∀ j c, limits[j]? = some c →
      c.low.val ≤ (l.start j).column ∧ (l.start j).column ≤ c.high.val

/-! ## Columns -/

@[step]
theorem tail_loop_spec (text : Slice U32) (result : Option Usize) (i : Usize)
    (hi : i.val ≤ text.length) :
    tail_loop text result i ⦃ r =>
      r.map (·.val) = (tailOf (lfs (text.val.drop i.val))).or (result.map (·.val)) ⦄ := by
  unfold tail_loop
  step*
  · have hlt : i.val < text.val.length := by scalar_tac
    have hd := cons_drop text.val i.val hlt
    split <;> step*
    all_goals
      rw [← hd, tailOf_lfs_cons, r_post, i3_post]
      cases hr : tailOf (lfs (text.val.drop (i.val + 1))) <;> simp_all
    scalar_tac
  · have hd : text.val.drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      scalar_tac
    simp [hd, lfs, tailOf]
termination_by text.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem tail_spec (text : Slice U32) :
    tail text ⦃ r => r.map (·.val) = tailOf (lfs text.val) ⦄ := by
  unfold tail
  step*
  simp_all

@[step]
theorem after_spec (text : Slice U32) (column : Usize) :
    after text column ⦃ r =>
      ∀ n, r = some n → n.val = colAfter column.val (lfs text.val) ⦄ := by
  unfold after
  step*
  · intro n hn
    have hsum := checked_add_some _ _ n hn
    simp_all [colAfter, ← o_post]
  · intro n hn
    simp_all [colAfter, ← o_post]

@[step]
theorem broken_after_spec (piece : Piece) (column otherwise : Usize) :
    broken_after piece column otherwise ⦃ r =>
      (piece.broken = none → r = some otherwise) ∧
        ∀ b n, piece.broken = some b → r = some n →
          n.val = colAfter column.val (lfs b.val) ⦄ := by
  unfold broken_after
  cases hb : piece.broken <;> step*
  simp_all

@[step]
theorem start_spec (piece : Piece) (stop : Columns) :
    start piece stop ⦃ r =>
      ∀ c, r = some c → ∀ s e, Opt piece s → stop.low.val ≤ e → e ≤ stop.high.val →
        c.low.val ≤ colAfter e s ∧ colAfter e s ≤ c.high.val ⦄ := by
  unfold start
  step*
  have h₀ := o_post column ‹_›
  have h₁ := o1_post column1 ‹_›
  simp only [deref_val] at h₀ h₁
  have key : ∀ s e, Opt piece s → stop.low.val ≤ e → e ≤ stop.high.val →
      (column.val ≤ colAfter e s ∧ colAfter e s ≤ column1.val) ∨
        (column2.val ≤ colAfter e s ∧ colAfter e s ≤ column3.val) := by
    intro s e hs hlo hhi
    have m₁ := colAfter_mono hlo s
    have m₂ := colAfter_mono hhi s
    rcases hs with rfl | ⟨b, hb, rfl⟩
    · left
      omega
    · right
      have h₂ := o2_post1 b column2 hb ‹_›
      have h₃ := o3_post1 b column3 hb ‹_›
      omega
  split <;> split
  all_goals
    step*
    intro c hc s e hs hlo hhi
    simp only [Option.some.injEq] at hc
    subst hc
    rcases key s e hs hlo hhi with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩ <;> constructor <;> scalar_tac

@[step]
theorem finish_spec (piece : Piece) (first : Columns) :
    finish piece first ⦃ r =>
      ∀ c, r = some c → ∀ s, first.low.val ≤ s → s ≤ first.high.val →
        c.low.val ≤ colAfter s (lfs piece.item.val) ∧
          colAfter s (lfs piece.item.val) ≤ c.high.val ⦄ := by
  unfold finish
  step*
  intro c hc s hlo hhi
  simp only [Option.some.injEq] at hc
  subst hc
  have h₀ := o_post column ‹_›
  have h₁ := o1_post column1 ‹_›
  simp only [deref_val] at h₀ h₁
  have m₁ := colAfter_mono hlo (lfs piece.item.val)
  have m₂ := colAfter_mono hhi (lfs piece.item.val)
  constructor <;> scalar_tac

@[step]
theorem bounds_loop_spec (pieces : Slice Piece) (limits : Vec Columns) (stop : Columns)
    (i : Usize) (hi : i.val ≤ pieces.length) (hlen : limits.length = i.val)
    (hinv : ∀ l, Candidate pieces.val l →
      (∀ j c, limits.val[j]? = some c →
        c.low.val ≤ (l.start j).column ∧ (l.start j).column ≤ c.high.val) ∧
      stop.low.val ≤ endCol l i.val ∧ endCol l i.val ≤ stop.high.val) :
    bounds_loop pieces limits stop i ⦃ r =>
      ∀ result, r = some result → Bounds pieces.val result.val ⦄ := by
  unfold bounds_loop
  step*
  · simp only [Vec.length] at hlen ⊢
    simp [limits1_post, hlen, i2_post]
  · intro l hl
    obtain ⟨hold, hlo, hhi⟩ := hinv l hl
    have hlt : i.val < pieces.val.length := by scalar_tac
    obtain ⟨hitem, hopt⟩ := hl i.val hlt
    rw [← p_post] at hitem hopt
    have hs := o_post columns ‹_› (l.gap i.val) (endCol l i.val) hopt hlo hhi
    refine ⟨?_, ?_⟩
    · intro j c hc
      rw [limits1_post] at hc
      by_cases hj : j < limits.val.length
      · rw [List.getElem?_append_left hj] at hc
        exact hold j c hc
      · obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp hc
        simp only [List.length_append, List.length_singleton] at hbound
        have hji : j = limits.val.length := by omega
        subst hji
        simp only [List.getElem?_concat_length, Option.some.injEq] at hc
        subst hc
        simp only [Vec.length] at hlen
        rw [hlen, start_column]
        exact hs
    · have hf := o1_post columns1 ‹_› (colAfter (endCol l i.val) (l.gap i.val)) hs.1 hs.2
      rw [i2_post, endCol, hitem]
      exact hf
  · intro result hr
    simp only [Option.some.injEq] at hr
    subst hr
    have hend : i.val = pieces.val.length := by scalar_tac
    refine ⟨by simp only [Vec.length] at hlen; omega, ?_⟩
    intro l hl j c hc
    exact (hinv l hl).1 j c hc
termination_by pieces.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem bounds_spec (pieces : Slice Piece) :
    bounds pieces ⦃ r => ∀ result, r = some result → Bounds pieces.val result.val ⦄ := by
  unfold bounds
  step*
  intro l hl
  simp [endCol]

/-! ## Gaps -/

theorem opt_none {p : Piece} (hb : p.broken = none) {s : Feeds} (h : Opt p s) :
    s = lfs p.flat.val := by
  rcases h with h | ⟨b, hb', _⟩
  · exact h
  · simp [hb] at hb'

theorem opt_some {p : Piece} {b : Vec U32} (hb : p.broken = some b) {s : Feeds} (h : Opt p s) :
    s = lfs p.flat.val ∨ s = lfs b.val := by
  rcases h with h | ⟨b', hb', h⟩
  · exact .inl h
  · simp only [hb, Option.some.injEq] at hb'
    subst hb'
    exact .inr h

theorem tail_isNone {o : Option Usize} {s : Feeds} (h : o.map (·.val) = tailOf s) :
    o.isNone = true ↔ tailOf s = none := by
  rw [← h]
  cases o <;> simp

theorem tail_isSome {o : Option Usize} {s : Feeds} (h : o.map (·.val) = tailOf s) :
    o.isSome = true ↔ tailOf s ≠ none := by
  rw [← h]
  cases o <;> simp

theorem lfs_eq_nil {text : List U32} : lfs text = [] ↔ text = [] := by
  simp [lfs]

theorem tailOf_ne_none_iff (s : Feeds) : tailOf s ≠ none ↔ true ∈ s := by
  rw [Ne, tailOf_none_iff, not_not]

@[step]
theorem breaks_always_spec (piece : Piece) :
    breaks_always piece ⦃ b => b = true → ∀ s, Opt piece s → tailOf s ≠ none ⦄ := by
  unfold breaks_always
  cases hb : piece.broken with
  | none =>
      step*
      simp only [deref_val] at o_post
      intro _ s hs
      rw [opt_none hb hs]
      exact fun h => ‹¬o.isNone = true› ((tail_isNone o_post).mpr h)
  | some broken =>
      step*
      simp only [deref_val] at o_post o1_post
      intro h1 s hs
      rcases opt_some hb hs with rfl | rfl
      · exact fun h => ‹¬o.isNone = true› ((tail_isNone o_post).mpr h)
      · exact (tail_isSome o1_post).mp h1

@[step]
theorem breaks_never_spec (piece : Piece) :
    breaks_never piece ⦃ b => b = true → ∀ s, Opt piece s → tailOf s = none ⦄ := by
  unfold breaks_never
  cases hb : piece.broken with
  | none =>
      step*
      simp only [deref_val] at o_post
      intro _ s hs
      rw [opt_none hb hs]
      exact not_not.mp ((tail_isSome o_post).not.mp ‹_›)
  | some broken =>
      step*
      simp only [deref_val] at o_post o1_post
      intro h1 s hs
      rcases opt_some hb hs with rfl | rfl
      · exact not_not.mp ((tail_isSome o_post).not.mp ‹_›)
      · exact (tail_isNone o1_post).mp h1

@[step]
theorem empty_always_spec (piece : Piece) :
    empty_always piece ⦃ b => b = true → ∀ s, Opt piece s → s = [] ⦄ := by
  unfold empty_always
  cases hb : piece.broken with
  | none =>
      step*
      intro _ s hs
      rw [opt_none hb hs, lfs_eq_nil]
      apply List.eq_nil_of_length_eq_zero
      scalar_tac
  | some broken =>
      step*
      intro h1 s hs
      rcases opt_some hb hs with rfl | rfl <;> rw [lfs_eq_nil] <;>
        apply List.eq_nil_of_length_eq_zero <;> scalar_tac

@[step]
theorem empty_never_spec (piece : Piece) :
    empty_never piece ⦃ b => b = true → ∀ s, Opt piece s → s ≠ [] ⦄ := by
  unfold empty_never
  cases hb : piece.broken with
  | none =>
      step*
      intro _ s hs
      rw [opt_none hb hs, Ne, lfs_eq_nil]
      intro h
      have : piece.flat.val.length = 0 := by simp [h]
      scalar_tac
  | some broken =>
      step*
      intro h1 s hs
      rcases opt_some hb hs with rfl | rfl <;> rw [Ne, lfs_eq_nil] <;> intro h
      · have : piece.flat.val.length = 0 := by simp [h]
        scalar_tac
      · have : broken.val.length = 0 := by simp [h]
        scalar_tac

/-- Item `k` or the gap before it has a line feed in every layout. -/
def BreakAt (pieces : List Piece) (j k : Nat) : Prop :=
  ∀ l, Candidate pieces l → (true ∈ l.gap k ∨ (k < j ∧ true ∈ l.item k))

/-- Neither item `k` nor the gap before it has a line feed in any layout. -/
def NoBreakAt (pieces : List Piece) (j k : Nat) : Prop :=
  ∀ l, Candidate pieces l → true ∉ l.gap k ∧ (k < j → true ∉ l.item k)

@[step]
theorem feeds_always_spec (pieces : Slice Piece) (i j : Usize) (hi : i.val < pieces.length) :
    feeds_always pieces i j ⦃ b => b = true → BreakAt pieces.val j.val i.val ⦄ := by
  unfold feeds_always
  step*
  · intro _ l hl
    obtain ⟨_, hopt⟩ := hl i.val hi
    rw [← p_post] at hopt
    exact .inl ((tailOf_ne_none_iff _).mp (b_post ‹_› _ hopt))
  · intro hsome l hl
    obtain ⟨hitem, _⟩ := hl i.val hi
    rw [← p_post] at hitem
    simp only [deref_val] at o_post
    refine .inr ⟨by scalar_tac, ?_⟩
    rw [hitem]
    exact (tailOf_ne_none_iff _).mp ((tail_isSome o_post).mp hsome)

@[step]
theorem feeds_never_spec (pieces : Slice Piece) (i j : Usize) (hi : i.val < pieces.length) :
    feeds_never pieces i j ⦃ b => b = true → NoBreakAt pieces.val j.val i.val ⦄ := by
  unfold feeds_never
  step*
  · intro _ l hl
    obtain ⟨_, hopt⟩ := hl i.val hi
    rw [← p_post] at hopt
    refine ⟨(tailOf_none_iff _).mp (b_post ‹_› _ hopt), ?_⟩
    intro hlt
    scalar_tac
  · intro hnone l hl
    obtain ⟨hitem, hopt⟩ := hl i.val hi
    rw [← p_post] at hitem hopt
    simp only [deref_val] at o_post
    refine ⟨(tailOf_none_iff _).mp (b_post ‹_› _ hopt), ?_⟩
    intro _
    rw [hitem]
    exact (tailOf_none_iff _).mp ((tail_isNone o_post).mp hnone)

@[step]
theorem feeds_somewhere_loop_spec (pieces : Slice Piece) (j : Usize) (found : Bool) (i : Usize)
    (hj : j.val < pieces.length) (hi : i.val ≤ j.val + 1) :
    feeds_somewhere_loop pieces j found i ⦃ r =>
      r = true → found = true ∨ ∃ k, i.val ≤ k ∧ k ≤ j.val ∧ BreakAt pieces.val j.val k ⦄ := by
  unfold feeds_somewhere_loop
  step*
termination_by j.val + 1 - i.val
decreasing_by scalar_decr_tac

@[step]
theorem feeds_somewhere_spec (pieces : Slice Piece) (anchor token : Usize)
    (hij : anchor.val < token.val) (hj : token.val < pieces.length) :
    feeds_somewhere pieces anchor token ⦃ b =>
      b = true → ∀ l, Candidate pieces.val l → true ∈ l.between anchor.val token.val ⦄ := by
  unfold feeds_somewhere
  step*
  obtain ⟨k, hik, hkj, hbreak⟩ := (b_post b_post1).resolve_left (by simp)
  exact (mem_between l _ _ true).mpr ⟨k, by scalar_tac, hkj, hbreak l b_post2⟩

@[step]
theorem feeds_nowhere_loop_spec (pieces : Slice Piece) (j : Usize) (none1 : Bool) (i : Usize)
    (hj : j.val < pieces.length) (hi : i.val ≤ j.val + 1) :
    feeds_nowhere_loop pieces j none1 i ⦃ r =>
      r = true → none1 = true ∧
        ∀ k, i.val ≤ k → k ≤ j.val → NoBreakAt pieces.val j.val k ⦄ := by
  unfold feeds_nowhere_loop
  step*
termination_by j.val + 1 - i.val
decreasing_by scalar_decr_tac

@[step]
theorem feeds_nowhere_spec (pieces : Slice Piece) (anchor token : Usize)
    (hij : anchor.val < token.val) (hj : token.val < pieces.length) :
    feeds_nowhere pieces anchor token ⦃ b =>
      b = true → ∀ l, Candidate pieces.val l → true ∉ l.between anchor.val token.val ⦄ := by
  unfold feeds_nowhere
  step*
  intro hmem
  obtain ⟨k, hik, hkj, hbreak⟩ := (mem_between l _ _ true).mp hmem
  obtain ⟨hgap, hitem⟩ := b_post b_post1 k (by scalar_tac) hkj l b_post2
  rcases hbreak with h | ⟨hlt, h⟩
  · exact hgap h
  · exact hitem hlt h

theorem between_succ (l : Layout) (i : Nat) : l.between i (i + 1) = l.gap (i + 1) := by
  simp [Layout.between]

theorem between_ne_nil_of_gap (l : Layout) {i j : Nat} (hij : i < j) (h : l.gap j ≠ []) :
    l.between i j ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  exact List.ne_nil_of_mem ((mem_between l i j x).mpr ⟨j, hij, Nat.le_refl j, .inl hx⟩)

theorem between_ne_nil_of_item (l : Layout) {i j : Nat} (hij : i + 1 < j)
    (h : l.item (i + 1) ≠ []) : l.between i j ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  exact List.ne_nil_of_mem
    ((mem_between l i j x).mpr ⟨i + 1, by omega, by omega, .inr ⟨hij, hx⟩⟩)

@[step]
theorem separated_spec (pieces : Slice Piece) (anchor token : Usize)
    (hij : anchor.val < token.val) (hj : token.val < pieces.length) :
    separated pieces anchor token ⦃ b =>
      b = true → ∀ l, Candidate pieces.val l → l.between anchor.val token.val ≠ [] ⦄ := by
  unfold separated
  step*
  · intro _ l hl
    obtain ⟨hitem, _⟩ := hl i1.val (by scalar_tac)
    rw [← p_post] at hitem
    apply between_ne_nil_of_item l (by scalar_tac)
    rw [← i1_post, hitem, Ne, lfs_eq_nil]
    intro h
    have : p.item.val.length = 0 := by simp [h]
    scalar_tac
  all_goals
    obtain ⟨_, hopt⟩ := b_post2 token.val hj
    rw [← p1_post] at hopt
    exact between_ne_nil_of_gap l hij (b_post b_post1 _ hopt)

@[step]
theorem joined_spec (pieces : Slice Piece) (anchor token : Usize)
    (hij : anchor.val < token.val) (hj : token.val < pieces.length) :
    joined pieces anchor token ⦃ b =>
      b = true → ∀ l, Candidate pieces.val l → l.between anchor.val token.val = [] ⦄ := by
  unfold joined
  step*
  obtain ⟨_, hopt⟩ := b_post2 token.val hj
  rw [← p_post] at hopt
  rw [show token.val = anchor.val + 1 by scalar_tac, between_succ]
  rw [show anchor.val + 1 = token.val by scalar_tac]
  exact b_post b_post1 _ hopt

/-- The guards that read the text between two items. -/
def gapEval (guard : layout_core.Guard) (text : Feeds) : Bool :=
  match guard with
  | .Ws => !text.isEmpty
  | .NoWs => text.isEmpty
  | .Linebreak => text.contains true
  | _ => false

@[step]
theorem gap_spec (pieces : Slice Piece) (anchor token : Usize) (guard : layout_core.Guard)
    (expect : Bool) :
    gap pieces anchor token guard expect ⦃ b =>
      b = true → ∀ l, Candidate pieces.val l →
        gapEval guard (l.between anchor.val token.val) = expect ⦄ := by
  unfold gap
  step*
  all_goals
    have h := b_post b_post1 l b_post2
    simp_all [gapEval]

/-! ## Positions -/

@[step]
theorem related_spec (guard : layout_core.Guard) (expect : Bool) (column low high : Usize) :
    related guard expect column low high ⦃ b =>
      b = true → ∀ c, low.val ≤ c → c ≤ high.val → laterEval guard c column.val = expect ⦄ := by
  unfold related
  cases guard <;> cases expect <;> step*
  all_goals
    intro h c hlo hhi
    simp [laterEval] at h ⊢
  all_goals scalar_tac

@[step]
theorem inline_spec (guard : layout_core.Guard) (expect : Bool) (width : Usize) :
    layout_core.inline guard expect width ⦃ b =>
      b = true → inlineEval guard width.val = expect ⦄ := by
  unfold layout_core.inline
  cases guard <;> cases expect <;> step*
  all_goals simp [inlineEval] at *
  all_goals scalar_tac

@[step]
theorem broken_tail_spec (piece : Piece) :
    broken_tail piece ⦃ r =>
      (piece.broken = none → r = none) ∧
        ∀ b, piece.broken = some b → r.map (·.val) = tailOf (lfs b.val) ⦄ := by
  unfold broken_tail
  cases hb : piece.broken <;> step*
  simp_all

@[step]
theorem same_width_spec (broken : Slice U32) (width : Usize) :
    same_width broken width ⦃ b =>
      b = true → tailOf (lfs broken.val) = none → broken.val.length = width.val ⦄ := by
  unfold same_width
  step*
  intro _ hnone
  exact absurd hnone ((tail_isSome o_post).mp ‹_›)

@[step]
theorem inline_width_spec (piece : Piece) :
    inline_width piece ⦃ r =>
      ∀ w, r = some w → ∀ s, Opt piece s → tailOf s = none → s.length = w.val ⦄ := by
  unfold inline_width
  cases hb : piece.broken with
  | none =>
      step*
      intro w hw s hs _
      simp only [Option.some.injEq] at hw
      subst hw
      rw [opt_none hb hs]
      simp
  | some broken =>
      step*
      intro w hw s hs hnone
      simp only [Option.some.injEq] at hw
      subst hw
      simp only [deref_val] at single_post
      rcases opt_some hb hs with rfl | rfl
      · simp
      · simpa using single_post ‹_› hnone

@[step]
theorem placed_spec (indent : Option Usize) (width : Usize) (guard : layout_core.Guard)
    (expect : Bool) (columns : Columns) :
    placed indent width guard expect columns ⦃ b =>
      b = true → ∀ w, indent = some w → ∀ c, columns.low.val ≤ c → c ≤ columns.high.val →
        laterEval guard c (w.val + width.val) = expect ⦄ := by
  unfold placed
  cases indent <;> step*

theorem map_val_some {o : Option Usize} {t : Option Nat} (h : o.map (·.val) = t) {w : Nat}
    (hw : t = some w) : ∃ w', o = some w' ∧ w'.val = w := by
  subst h
  cases o with
  | none => simp at hw
  | some w' => exact ⟨w', rfl, by simpa using hw⟩

/-- A separator option with a line feed starts the token's line there, which
    the two `placed` checks of `step` cover. -/
theorem scan_separator {l : Layout} {guard : layout_core.Guard} {expect : Bool}
    {c i j index width : Nat} {piece : Piece} {o o1 : Option Usize}
    (hopt : Opt piece (l.gap index))
    (hflat : o.map (·.val) = tailOf (lfs piece.flat.val))
    (hbroken : ∀ b, piece.broken = some b → o1.map (·.val) = tailOf (lfs b.val))
    (hplaced : ∀ w, o = some w → laterEval guard c (w.val + width) = expect)
    (hplaced1 : ∀ w, o1 = some w → laterEval guard c (w.val + width) = expect)
    (hi : i < index) (hj : index ≤ j) (hscan : Scan l guard expect c i j index width)
    (w : Nat) (hw : tailOf (l.gap index) = some w) :
    posEval guard c (span l i (j - i)) = expect := by
  apply scan_break hi hj hscan w hw
  rcases hopt with hflat' | ⟨b, hb, hbroken'⟩
  · rw [hflat'] at hw
    obtain ⟨w', ho, rfl⟩ := map_val_some hflat hw
    exact hplaced w' ho
  · rw [hbroken'] at hw
    obtain ⟨w', ho, rfl⟩ := map_val_some (hbroken b hb) hw
    exact hplaced1 w' ho

@[step]
theorem step_spec (pieces : Slice Piece) (index width : Usize) (guard : layout_core.Guard)
    (expect : Bool) (columns : Columns) :
    step pieces index width guard expect columns ⦃ r =>
      r.valid = true → ∀ i j : Nat, i < index.val → index.val ≤ j → ∀ l c,
        Candidate pieces.val l → columns.low.val ≤ c → c ≤ columns.high.val →
        Scan l guard expect c i j index.val width.val →
        Reached l guard expect c i j r.scanning (index.val - 1) r.width.val ⦄ := by
  unfold step
  step*
  all_goals
    intro hvalid i j hi hj l c hl hlo hhi hscan
    have hindex : index.val < pieces.val.length := by scalar_tac
    obtain ⟨_, hopt⟩ := hl index.val hindex
    rw [← piece_post] at hopt
    simp only [deref_val] at o_post
    have hbreak := scan_separator hopt o_post o1_post1
      (fun w ho => b_post ‹b = true› w ho c hlo hhi)
      (fun w ho => b1_post ‹b1 = true› w ho c hlo hhi) hi hj hscan
    simp only [Reached, Bool.false_eq_true, ↓reduceIte]
  · cases hw : tailOf (l.gap index.val) with
    | none => exact absurd hw (b2_post ‹_› _ hopt)
    | some w => exact hbreak w hw
  · cases hw : tailOf (l.gap index.val) with
    | some w => exact .inl (hbreak w hw)
    | none =>
        obtain ⟨hprev, _⟩ := hl i1.val (by scalar_tac)
        rw [← p_post] at hprev
        simp only [deref_val] at o4_post
        have hlen := o2_post extra ‹_› _ hopt hw
        rw [‹o3 = some width1›] at o3_post
        rw [‹o5 = some width2›] at o5_post
        have hitem : tailOf (l.item (index.val - 1)) = none := by
          rw [← i1_post, hprev, ← o4_post, ‹o4 = none›]
          rfl
        have hnext := scan_next hi hj hscan hw hitem
        have hwidth : width2.val =
            width.val + (l.gap index.val).length + (l.item (index.val - 1)).length := by
          rw [← i1_post, hprev, hlen, lfs_length]
          scalar_tac
        rw [hwidth]
        exact hnext
  · cases hw : tailOf (l.gap index.val) with
    | some w => exact hbreak w hw
    | none =>
        obtain ⟨hprev, _⟩ := hl i1.val (by scalar_tac)
        rw [← p_post] at hprev
        simp only [deref_val] at o4_post
        have hlen := o2_post extra ‹_› _ hopt hw
        rw [‹o3 = some width1›] at o3_post
        rw [‹o4 = some _›, Option.map_some] at o4_post
        have hplaced := b3_post hvalid _ rfl c hlo hhi
        refine scan_item hi hj hscan hw _ (by rw [← i1_post, hprev]; exact o4_post.symm) ?_
        rw [hlen, ← hplaced]
        congr 1
        scalar_tac

@[step]
theorem position_loop_spec (pieces : Slice Piece) (columns : Columns) (anchor : Usize)
    (guard : layout_core.Guard) (expect : Bool) (width index : Usize) (scanning valid : Bool)
    (hlo : anchor.val ≤ index.val) :
    position_loop pieces columns anchor guard expect width index scanning valid
      ⦃ width' scanning' valid' =>
        valid' = true → valid = true ∧ ∀ token, index.val ≤ token → ∀ l c,
          Candidate pieces.val l → columns.low.val ≤ c → c ≤ columns.high.val →
          Reached l guard expect c anchor.val token scanning index.val width.val →
          Reached l guard expect c anchor.val token scanning' anchor.val width'.val ⦄ := by
  unfold position_loop
  step*
  · obtain ⟨hnext, hrec⟩ := width'_post valid'_post
    apply hrec token (by scalar_tac) l c width'_post1 c_post c_post1
    rw [index1_post]
    exact next_post hnext anchor.val token (by scalar_tac) token_post l c width'_post1 c_post
      c_post1 (by simpa [Reached] using width'_post2)
  · intro hvalid
    exact ⟨hvalid, fun token _ l c _ _ _ h => by simpa [Reached] using h⟩
termination_by index.val
decreasing_by scalar_decr_tac

@[step]
theorem position_spec (pieces : Slice Piece) (columns : Columns) (anchor token : Usize)
    (guard : layout_core.Guard) (expect : Bool) :
    position pieces columns anchor token guard expect ⦃ b =>
      b = true → anchor.val ≤ token.val ∧ ∀ l c, Candidate pieces.val l →
        columns.low.val ≤ c → c ≤ columns.high.val →
        posEval guard c (span l anchor.val (token.val - anchor.val)) = expect ⦄ := by
  unfold position
  step*
  · refine ⟨by scalar_tac, fun l c hl hlo hhi => ?_⟩
    have hinit : Reached l guard expect c anchor.val token.val true token.val 0 := by
      simp [Reached, Scan, span, tailOf]
    have h := width_post ‹valid = true› token.val (Nat.le_refl _) l c hl hlo hhi hinit
    rw [‹scanning = true›] at h
    simp only [Reached, ↓reduceIte] at h
    exact scan_end h (b_post b_post1)
  · intro _
    refine ⟨by scalar_tac, fun l c hl hlo hhi => ?_⟩
    have hinit : Reached l guard expect c anchor.val token.val true token.val 0 := by
      simp [Reached, Scan, span, tailOf]
    have h := width_post ‹valid = true› token.val (Nat.le_refl _) l c hl hlo hhi hinit
    have hs : scanning = false := by simpa using ‹¬scanning = true›
    rw [hs] at h
    simpa [Reached] using h

@[step]
theorem broken_anchor_spec (piece : Piece) :
    broken_anchor piece ⦃ r =>
      (r = none → ∀ s, Opt piece s → tailOf s = none) ∧
        ∀ columns, r = some columns → ∀ s w, Opt piece s → tailOf s = some w →
          columns.low.val ≤ w ∧ w ≤ columns.high.val ⦄ := by
  unfold broken_anchor
  step*
  all_goals
    simp only [deref_val] at o_post
    have key : ∀ s, Opt piece s → tailOf s = o.map (·.val) ∨ tailOf s = o1.map (·.val) := by
      intro s hs
      rcases hs with rfl | ⟨b, hb, rfl⟩
      · exact .inl o_post.symm
      · exact .inr (o1_post1 b hb).symm
    refine ⟨?_, ?_⟩
    · intro hnone s hs
      rcases key s hs with h | h <;> simp_all
    · intro columns hc s w hs hw
      rcases key s hs with h | h <;> simp_all <;> subst hc <;> simp <;> scalar_tac

/-! ## Atoms and clauses -/

/-- The guard as the specification names it. -/
def specGuard : layout_core.Guard → CanonicalLeanSource.Layout.Guard
  | .Ws => .ws
  | .NoWs => .noWs
  | .Linebreak => .linebreak
  | .ColGt => .colGt
  | .ColGe => .colGe
  | .ColEq => .colEq
  | .LineEq => .lineEq
  | .ColIs => .colIs

/-- The atom as the specification reads it. -/
def specAtom (a : layout_core.Atom) : CanonicalLeanSource.Layout.Atom :=
  ⟨specGuard a.guard, a.token.val, a.anchor.map (·.val), a.expect, a.after_break⟩

theorem start_span (l : Layout) {i j : Nat} (h : i ≤ j) :
    l.start j = (l.start i).advance (span l i (j - i)) := by
  have hs := start_add l i (j - i)
  rwa [Nat.add_sub_cancel' h] at hs

/-- A positional guard in terms of the anchor's column and the text from the
    anchor to the token. -/
theorem eval_position (l : Layout) (guard : layout_core.Guard) (token anchor : Nat)
    (expect afterBreak : Bool) (h : anchor ≤ token)
    (hguard : guard = .ColGt ∨ guard = .ColGe ∨ guard = .ColEq ∨ guard = .LineEq) :
    Atom.eval l ⟨specGuard guard, token, some anchor, expect, afterBreak⟩ =
      posEval guard (l.start anchor).column (span l anchor (token - anchor)) := by
  have hs := start_span l h
  have hcount := count_eq_zero_iff (span l anchor (token - anchor))
  rcases hguard with rfl | rfl | rfl | rfl
  all_goals
    simp only [Atom.eval, specGuard, hs, advance_column, advance_line, posEval, colAfter]
    cases ht : tailOf (span l anchor (token - anchor)) with
    | some w => simp_all [laterEval]
    | none => simp_all [inlineEval, List.length_pos_iff]

@[step]
theorem anchored_spec (pieces : Slice Piece) (limits : Slice Columns) (atom : layout_core.Atom)
    (anchor : Usize) (hbounds : Bounds pieces.val limits.val) :
    anchored pieces limits atom anchor ⦃ b =>
      b = true → ∀ l, Candidate pieces.val l →
        (atom.after_break = true → true ∈ l.gap anchor.val) →
        anchor.val ≤ atom.token.val ∧
          posEval atom.guard (l.start anchor.val).column
            (span l anchor.val (atom.token.val - anchor.val)) = atom.expect ⦄ := by
  unfold anchored
  step*
  · intro _ l hl hmem
    obtain ⟨_, hopt⟩ := hl anchor.val (by scalar_tac)
    rw [← p_post] at hopt
    exact absurd hmem ((tailOf_none_iff _).mp (o_post ‹_› _ hopt))
  · obtain ⟨hle, hpos⟩ := b_post b_post1
    refine ⟨hle, ?_⟩
    obtain ⟨_, hopt⟩ := b_post2 anchor.val (by scalar_tac)
    rw [← p_post] at hopt
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp ((tailOf_ne_none_iff _).mpr b_post3)
    rw [start_column_broken l _ w hw]
    have hb := o_post1 columns ‹_› _ w hopt hw
    exact hpos l w b_post2 hb.1 hb.2
  · obtain ⟨hle, hpos⟩ := b_post b_post1
    refine ⟨hle, ?_⟩
    have hb := hbounds.2 l b_post2 anchor.val columns (by simp [columns_post])
    exact hpos l _ b_post2 hb.1 hb.2

theorem holds_position (l : Layout) (guard : layout_core.Guard) (token anchor : Usize)
    (expect after_break : Bool)
    (hguard : guard = .ColGt ∨ guard = .ColGe ∨ guard = .ColEq ∨ guard = .LineEq)
    (h : (after_break = true → true ∈ l.gap anchor.val) →
      anchor.val ≤ token.val ∧
        posEval guard (l.start anchor.val).column
          (span l anchor.val (token.val - anchor.val)) = expect) :
    (specAtom ⟨guard, token, some anchor, expect, after_break⟩).holds l := by
  intro hconcerns
  obtain ⟨hle, hpos⟩ := h (by
    intro hab
    subst hab
    simpa [Atom.concerns, specAtom] using hconcerns)
  have heval := eval_position l guard token.val anchor.val expect after_break hle hguard
  simpa [specAtom, heval] using hpos

theorem holds_colIs_true (l : Layout) (token col : Usize) (bounds : Columns)
    (hb : bounds.low.val ≤ (l.start token.val).column ∧ (l.start token.val).column ≤ bounds.high.val)
    (h1 : bounds.low.val = col.val) (h2 : bounds.high.val = col.val) :
    (specAtom ⟨.ColIs, token, some col, true, false⟩).holds l := by
  intro _
  dsimp only [Atom.eval, specAtom, specGuard, Option.map_some]
  exact decide_eq_true (by omega)

theorem holds_colIs_false (l : Layout) (token col : Usize) (bounds : Columns)
    (hb : bounds.low.val ≤ (l.start token.val).column ∧ (l.start token.val).column ≤ bounds.high.val)
    (h : bounds.high.val < col.val ∨ col.val < bounds.low.val) :
    (specAtom ⟨.ColIs, token, some col, false, false⟩).holds l := by
  intro _
  dsimp only [Atom.eval, specAtom, specGuard, Option.map_some]
  exact decide_eq_false (by omega)

@[step]
theorem holds_spec (pieces : Slice Piece) (limits : Slice Columns) (atom : layout_core.Atom)
    (hbounds : Bounds pieces.val limits.val) :
    holds pieces limits atom ⦃ b =>
      b = true → ∀ l, Candidate pieces.val l → (specAtom atom).holds l ⦄ := by
  unfold holds
  rcases atom with ⟨guard, token, anchor, expect, after_break⟩
  cases guard <;> cases anchor <;> step*
  all_goals first
    | (intro h l _
       simp_all [Atom.holds, Atom.eval, specAtom, specGuard]
       done)
    | (have h := b_post b_post1 l b_post2
       intro _
       simpa [Atom.eval, specAtom, specGuard, gapEval] using h)
    | exact holds_position l _ _ _ _ _ (by simp) (b_post b_post1 l b_post2)
    | (intro _ l hl
       have hb := hbounds.2 l hl token.val col (by simp [col_post])
       exact holds_colIs_true l token _ col hb (by simp_all) (by simp_all))
    | (intro _ l hl
       have hb := hbounds.2 l hl token.val col (by simp [col_post])
       refine holds_colIs_false l token _ col hb ?_
       first | (left; simp_all; done) | (right; simp_all))

@[step]
theorem proved_loop_spec (pieces : Slice Piece) (limits : Slice Columns)
    (atoms : Slice layout_core.Atom) (found : Bool) (i : Usize)
    (hbounds : Bounds pieces.val limits.val) :
    proved_loop pieces limits atoms found i ⦃ r =>
      r = true → found = true ∨
        ∃ atom ∈ atoms.val, ∀ l, Candidate pieces.val l → (specAtom atom).holds l ⦄ := by
  unfold proved_loop
  step*
  right
  rcases r_post r_post1 with h | h
  · exact ⟨a, by simp [a_post], found1_post h⟩
  · exact h
termination_by atoms.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem proved_spec (pieces : Slice Piece) (limits : Slice Columns)
    (atoms : Slice layout_core.Atom) (hbounds : Bounds pieces.val limits.val) :
    proved pieces limits atoms ⦃ r =>
      r = true → ∃ atom ∈ atoms.val, ∀ l, Candidate pieces.val l → (specAtom atom).holds l ⦄ := by
  unfold proved
  step*

/-- Every clause from the `i`th on has an atom that holds in every layout. -/
def Proved (pieces : List Piece) (clauses : List (Vec layout_core.Atom)) (i : Nat) : Prop :=
  ∀ k, i ≤ k → ∀ clause, clauses[k]? = some clause →
    ∃ atom ∈ clause.val, ∀ l, Candidate pieces l → (specAtom atom).holds l

@[step]
theorem verified_loop_spec (pieces : Slice Piece) (clauses : Slice (Vec layout_core.Atom))
    (limits : Vec Columns) (valid : Bool) (i : Usize)
    (hbounds : Bounds pieces.val limits.val) :
    verified_loop pieces clauses limits valid i ⦃ r =>
      r = true → valid = true ∧ Proved pieces.val clauses.val i.val ⦄ := by
  unfold verified_loop
  step*
  · simpa using hbounds
  · obtain ⟨hvalid, hrest⟩ := r_post r_post1
    intro k hk clause hclause
    by_cases hki : k = i.val
    · subst hki
      have hv : clause = v := by
        have hlt : i.val < clauses.val.length := by scalar_tac
        rw [List.getElem?_eq_getElem hlt] at hclause
        simp only [Option.some.injEq] at hclause
        rw [v_post, hclause]
      subst hv
      simpa using valid1_post hvalid
    · exact hrest k (by scalar_tac) clause hclause
  · intro hvalid
    refine ⟨hvalid, ?_⟩
    intro k hk clause hclause
    have hlen : clauses.val.length ≤ k := by scalar_tac
    simp [List.getElem?_eq_none hlen] at hclause
termination_by clauses.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem verified_spec (pieces : Slice Piece) (clauses : Slice (Vec layout_core.Atom)) :
    verified pieces clauses ⦃ r =>
      r = true → ∀ clause ∈ clauses.val, ∃ atom ∈ clause.val,
        ∀ l, Candidate pieces.val l → (specAtom atom).holds l ⦄ := by
  unfold verified
  step*
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem r_post2
  exact r_post r_post1 k (Nat.zero_le _) _ (List.getElem?_eq_getElem hk)

/-- The decision procedure is sound: when `layout_core::verified` returns
    `true`, every clause holds in every candidate layout. -/
theorem verified_sound (pieces : Slice Piece) (clauses : Slice (Vec layout_core.Atom))
    (h : verified pieces clauses = ok true) (l : Layout) (hl : Candidate pieces.val l) :
    ∀ clause ∈ clauses.val, ∃ atom ∈ clause.val, (specAtom atom).holds l := by
  have hs : ∀ clause ∈ clauses.val, ∃ atom ∈ clause.val,
      ∀ l, Candidate pieces.val l → (specAtom atom).holds l := by
    have hs := verified_spec pieces clauses
    simpa [h] using hs
  intro clause hclause
  obtain ⟨atom, hatom, hall⟩ := hs clause hclause
  exact ⟨atom, hatom, hall l hl⟩

#print axioms verified_sound

end CanonicalProof.Layout
