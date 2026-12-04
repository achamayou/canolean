import Conformance

open Aeneas Aeneas.Std Result WP
open Aeneas.Std.alloc.vec
open canolean canonical_core ranked_core

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace CanonicalProof.Ranked

abbrev Cost := Nat × Nat

def value (s : Score) : Cost := (s.overflow.val, s.linefeeds.val)

def capScan : List U32 → Nat → Nat → Nat → Nat × Nat × Nat
  | [], column, overflow, linefeeds => (column, overflow, linefeeds)
  | c :: cs, column, overflow, linefeeds =>
      if c = 10#u32 then capScan cs 0 overflow (linefeeds + 1)
      else if column = 100 then capScan cs column (overflow + 1) linefeeds
      else capScan cs (column + 1) overflow linefeeds

theorem capScan_bound (xs : List U32) (column ov lf : Nat) (hc : column ≤ 100) :
    (capScan xs column ov lf).1 ≤ 100 := by
  induction xs generalizing column ov lf with
  | nil => exact hc
  | cons c cs ih =>
      simp only [capScan]
      split
      · exact ih _ _ _ (by omega)
      · split
        · exact ih _ _ _ hc
        · exact ih _ _ _ (by omega)

@[step]
theorem advance_loop_spec (text : Slice U32) (column ov lf i : Usize)
    (hc : column.val ≤ 100) :
    advance_loop text column ov lf i ⦃ result =>
      ∀ t, result = some t →
        (t.column.val, t.score.overflow.val, t.score.linefeeds.val) =
          capScan (text.val.drop i.val) column.val ov.val lf.val ⦄ := by
  unfold advance_loop
  step*
  all_goals simp_all [capScan]
  all_goals
    have hi : i.val < text.length := by simpa using ‹i < text.len›
    have hdrop := cons_drop text.val i.val hi
    rw [← hdrop]
    simp_all [capScan]
termination_by text.length - i.val
decreasing_by
  all_goals
    have hi : i.val < text.length := by simpa using ‹i < text.len›
    scalar_decr_tac

@[step]
theorem advance_spec (text : Slice U32) (column : Usize) :
    advance text column ⦃ result =>
      ∀ t, result = some t →
        t.column.val ≤ 100 ∧
        (t.column.val, t.score.overflow.val, t.score.linefeeds.val) =
          capScan text.val column.val 0 0 ⦄ := by
  unfold advance
  step*
  all_goals simp_all [COLUMNS]
  all_goals
    have hc : column.val ≤ 100 := by scalar_tac
    have hb := capScan_bound text.val column.val 0 0 hc
    grind

@[step]
theorem add_spec (a b : Score) :
    ranked_core.add a b ⦃ result =>
      ∀ s, result = some s → value s =
        (a.overflow.val + b.overflow.val, a.linefeeds.val + b.linefeeds.val) ⦄ := by
  unfold ranked_core.add
  step*
  simp_all [Ranked.value]

def gap (p : Piece) (broken : Bool) : List U32 :=
  if broken then (p.broken.map Vec.val).getD [] else p.flat.val

def allowed (p : Piece) (broken : Bool) : Prop :=
  broken = true → p.broken.isSome = true

def nextCost (next : List Score) (column : Nat) : Cost :=
  ((next.map value)[column]?).getD (0, 0)

def edge (p : Piece) (broken : Bool) (column : Nat) (next : List Score) : Cost :=
  let state := capScan (gap p broken ++ p.item.val) column 0 0
  let tail := nextCost next state.1
  (state.2.1 + tail.1, state.2.2 + tail.2)

theorem capScan_shift (xs : List U32) (column ov lf a b : Nat) :
    capScan xs column (ov + a) (lf + b) =
      let state := capScan xs column ov lf
      (state.1, state.2.1 + a, state.2.2 + b) := by
  induction xs generalizing column ov lf with
  | nil => rfl
  | cons c cs ih =>
      simp only [capScan]
      split
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih 0 ov (lf + 1)
      · split
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih column (ov + 1) lf
        · exact ih (column + 1) ov lf

theorem capScan_append (xs ys : List U32) (column ov lf : Nat) :
    capScan (xs ++ ys) column ov lf =
      let state := capScan xs column ov lf
      capScan ys state.1 state.2.1 state.2.2 := by
  induction xs generalizing column ov lf with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.cons_append, capScan]
      split
      · exact ih _ _ _
      · split <;> exact ih _ _ _

theorem edge_known (p : Piece) (broken : Bool) (column : Nat) (next : List Score)
    (a b : Transition)
    (ha : (a.column.val, a.score.overflow.val, a.score.linefeeds.val) =
      capScan (gap p broken) column 0 0)
    (hb : (b.column.val, b.score.overflow.val, b.score.linefeeds.val) =
      capScan p.item.val a.column.val 0 0)
    (hi : b.column.val < next.length) :
    edge p broken column next =
      (a.score.overflow.val + b.score.overflow.val + next[b.column.val].overflow.val,
        a.score.linefeeds.val + b.score.linefeeds.val + next[b.column.val].linefeeds.val) := by
  unfold edge
  rw [capScan_append, ← ha]
  have hshift := capScan_shift p.item.val a.column.val 0 0
    a.score.overflow.val a.score.linefeeds.val
  simp only [Nat.zero_add] at hshift
  rw [hshift, ← hb]
  simp [nextCost, Ranked.value, hi, Nat.add_comm]

@[step]
theorem branch_spec (p : Piece) (broken : Bool) (column : Usize) (next : Slice Score) :
    branch p broken column next ⦃ result =>
      ∀ s, result = some s →
        allowed p broken ∧ value s = edge p broken column.val next.val ⦄ := by
  unfold branch
  cases broken
  all_goals step*
  all_goals simp_all [allowed, Ranked.value]
  all_goals first
  | have he := edge_known p false column.val next.val state state1
      (by simpa [Ranked.gap] using o_post.2) o1_post.2 (by scalar_tac)
    exact he.symm
  | have he := edge_known p true column.val next.val state state1
      (by simpa [Ranked.gap, ‹p.broken = some _›] using o_post.2) o1_post.2 (by scalar_tac)
    exact he.symm

def less (a b : Cost) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

instance (a b : Cost) : Decidable (less a b) := inferInstanceAs (Decidable (_ ∨ _))

def policy (p : Piece) (column : Nat) (next : List Score) : Bool :=
  p.broken.isSome && decide (less (edge p true column next) (edge p false column next))

def optimum (p : Piece) (column : Nat) (next : List Score) : Cost :=
  edge p (policy p column next) column next

@[step]
theorem best_branch_spec (p : Piece) (column : Usize) (next : Slice Score) :
    best_branch p column next ⦃ result =>
      ∀ pair, result = some pair →
        pair.2 = policy p column.val next.val ∧ value pair.1 = optimum p column.val next.val ⦄ := by
  unfold best_branch
  step*
  all_goals simp_all [policy, optimum, less, Ranked.value]
  all_goals
    rw [← o_post.2, ← o1_post.2]
    simp_all
  have hn : ¬(score1.overflow.val < score.overflow.val ∨
    score1.overflow.val = score.overflow.val ∧ score1.linefeeds.val < score.linefeeds.val) := by omega
  simp [hn]

@[step]
theorem equal_spec (a b : Score) :
    ranked_core.equal a b ⦃ result => result = decide (value a = value b) ⦄ := by
  unfold ranked_core.equal
  step*
  all_goals simp_all [Ranked.value]
  constructor
  · intro h; exact congrArg UScalar.val h
  · exact UScalar.eq_of_val_eq

def RowGood (p : Piece) (current next : List Score) : Prop :=
  current.length = 101 ∧ next.length = 101 ∧
    ∀ column, column < 101 → nextCost current column = optimum p column next

@[step]
theorem verify_row_loop_spec
    (p : Piece) (current next : Slice Score) (column : Usize) (valid : Bool)
    (hcur : current.length = 101) (hnext : next.length = 101) :
    verify_row_loop p current next column valid ⦃ result =>
      result = true → valid = true ∧
        ∀ j, column.val ≤ j → j < 101 →
          nextCost current.val j = optimum p j next.val ⦄ := by
  unfold verify_row_loop
  step*
  all_goals simp_all [COLUMNS]
  all_goals first
  | solve
    | intro hv j hj hjmax
      omega
  |
    cases o with
    | none =>
        step*
    | some pair =>
        rcases pair with ⟨score, broken⟩
        step*
        simp_all
        by_cases he : j = column.val
        · subst j
          have hs : value score = optimum p column.val next.val := by
            cases broken
            · exact ((o_post score).1 rfl rfl).2
            · exact ((o_post score).2 rfl rfl).2
          have hb : column.val < current.val.length := by omega
          simpa [nextCost, hb] using valid1_post.symm.trans hs
        · exact result_post.2 j (by omega) j_post1
termination_by 101 - column.val
decreasing_by
  all_goals
    have hc : column.val < 101 := by simpa [COLUMNS] using ‹column < COLUMNS›
    scalar_decr_tac

@[step]
theorem verify_row_spec (p : Piece) (current next : Slice Score) :
    verify_row p current next ⦃ result =>
      result = true → RowGood p current.val next.val ⦄ := by
  unfold verify_row
  step*
  all_goals simp_all [RowGood, COLUMNS]

@[step]
theorem verify_terminal_spec (terminal : Vec Score) (column : Usize) (valid : Bool)
    (hlen : terminal.length = 101) :
    verify_loop0 terminal column valid ⦃ result =>
      result = true → valid = true ∧
        ∀ j, column.val ≤ j → j < 101 → nextCost terminal.val j = (0, 0) ⦄ := by
  unfold verify_loop0
  step*
  all_goals simp_all [COLUMNS, Ranked.value]
  all_goals first
  | solve | intro _ j hj hm; omega
  | solve
    | have hc : column.val < 101 := by simpa [COLUMNS] using ‹column < COLUMNS›
      scalar_tac
  |
    by_cases he : j = column.val
    · subst j
      simp only [Vec.length] at hlen
      have hb : column.val < terminal.val.length := by omega
      simpa [nextCost, Ranked.value, hb] using valid1_post
    · exact result_post.2 j (by omega) j_post1
termination_by 101 - column.val
decreasing_by
  have hc : column.val < 101 := by simpa [COLUMNS] using ‹column < COLUMNS›
  scalar_decr_tac

def rowAt (rows : List (Vec Score)) (i : Nat) : List Score :=
  ((rows[i]?).map Vec.val).getD []

@[step]
theorem verify_rows_spec (pieces : Slice Piece) (rows : Slice (Vec Score))
    (valid : Bool) (i : Usize) (hlen : rows.length = pieces.length + 1) :
    verify_loop1 pieces rows valid i ⦃ result =>
      result = true → valid = true ∧
        ∀ j, i.val ≤ j → ∀ hj : j < pieces.val.length,
          RowGood (pieces.val[j]'hj) (rowAt rows.val j) (rowAt rows.val (j + 1)) ⦄ := by
  unfold verify_loop1
  step*
  simp_all
  by_cases he : j = i.val
  · subst j
    have hl : rows.val.length = pieces.val.length + 1 := by simpa using hlen
    have hb : i.val < rows.val.length := by omega
    have hb' : i.val + 1 < rows.val.length := by omega
    simpa [rowAt, hb, hb'] using valid1_post
  · exact result_post.2 j (by omega) j_post1
termination_by pieces.length - i.val
decreasing_by
  have hi : i.val < pieces.length := by simpa using ‹i < pieces.len›
  scalar_decr_tac

def TableGood (pieces : List Piece) (rows : List (Vec Score)) : Prop :=
  rows.length = pieces.length + 1 ∧
  (rowAt rows pieces.length).length = 101 ∧
  (∀ c, c < 101 → nextCost (rowAt rows pieces.length) c = (0, 0)) ∧
  ∀ i, ∀ hi : i < pieces.length, RowGood (pieces[i]'hi) (rowAt rows i) (rowAt rows (i + 1))

@[step]
theorem verify_spec (pieces : Slice Piece) (rows : Slice (Vec Score)) :
    ranked_core.verify pieces rows ⦃ result =>
      result = true → TableGood pieces.val rows.val ⦄ := by
  unfold ranked_core.verify
  step*
  all_goals simp_all [TableGood, COLUMNS, rowAt]
  have hlen : rows.val.length = pieces.val.length + 1 := by scalar_tac
  have hi : pieces.val.length < rows.val.length := by omega
  simp_all

end CanonicalProof.Ranked
