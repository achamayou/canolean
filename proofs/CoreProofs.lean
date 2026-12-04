import CanonicalCore
import Canolean.CanonicalLeanSource

open Aeneas Aeneas.Std Result WP
open Aeneas.Std.alloc.vec
open canolean canonical_core

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace CanonicalProof

def ways : List Piece → Nat
  | [] => 1
  | piece :: rest => (if piece.broken.isSome then 2 else 1) * ways rest

theorem ways_pos (pieces : List Piece) : 0 < ways pieces := by
  induction pieces with
  | nil => simp [ways]
  | cons p ps ih => simp only [ways]; split <;> omega

theorem ways_drop (pieces : List Piece) (i : Nat) (hi : i < pieces.length) :
    ways (pieces.drop i) =
      (if pieces[i].broken.isSome then 2 else 1) * ways (pieces.drop (i + 1)) := by
  induction pieces generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
      cases i with
      | zero => simp [ways]
      | succ i => simpa using ih i (by simpa using hi)

theorem cons_drop {α} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs[i] :: xs.drop (i + 1) = xs.drop i := by
  simp

theorem checked_add_some (x y z : Usize)
    (h : Usize.checked_add x y = some z) : z.val = x.val + y.val := by
  change Option.ofResult (UScalar.tryMk .Usize (x.val + y.val)) = some z at h
  simp only [UScalar.tryMk, UScalar.tryMkOpt] at h
  split at h
  · simp only [ofOption, Option.ofResult, Result.match.ok, Option.some.injEq] at h
    rw [← h]
    exact UScalar.ofNatCore_val_eq _
  · simp [ofOption, Option.ofResult] at h

theorem bind_success {α β} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m using Result.cases <;> simp_all

@[simp]
theorem deref_val {α} (v : Vec α) : v.deref.val = v.val := by
  simp [Vec.deref, Vec.val]

theorem score_less_correct (a b : Score) :
    score_less a b = ok (decide
      (a.overflow.val < b.overflow.val ∨
        (a.overflow.val = b.overflow.val ∧ a.linefeeds.val < b.linefeeds.val))) := by
  unfold score_less
  split <;> simp_all
  split <;> simp_all

@[step]
theorem append_loop_spec (source : alloc.vec.Vec U32) (text : Slice U32) (i : Usize)
    (hsize : source.length + (text.length - i.val) ≤ Usize.max) :
    append_loop source text i ⦃ output =>
      output.val = source.val ++ text.val.drop i.val ⦄ := by
  unfold append_loop
  step*
  · have hi : i.val < text.length := by simpa using ‹i < text.len›
    simp_all [Vec.length]
    omega
  · have hi : i.val < text.length := by simpa using ‹i < text.len›
    simp_all [List.append_assoc, cons_drop text.val i.val hi]
  · simp_all
termination_by text.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem append_spec (source : alloc.vec.Vec U32) (text : Slice U32)
    (hsize : source.length + text.length ≤ Usize.max) :
    canonical_core.append source text ⦃ output =>
      output.val = source.val ++ text.val ⦄ := by
  unfold canonical_core.append
  step*
  simp_all

def maxSize : List Piece → Nat
  | [] => 0
  | p :: ps =>
      (match p.broken with
        | none => p.flat.length
        | some b => max p.flat.length b.length) + p.item.length + maxSize ps

@[step]
theorem piece_size_spec (p : Piece) :
    piece_size p ⦃ result =>
      ∀ n, result = some n →
        n.val = (match p.broken with
          | none => p.flat.length
          | some b => max p.flat.length b.length) + p.item.length ⦄ := by
  unfold piece_size
  cases p.broken <;> step*
  all_goals simp_all [Vec.length]
  all_goals first
  | intro n hn
    have hh := checked_add_some _ _ n hn
    simpa only [Usize.ofNatCore_val_eq] using hh
  | split <;> step* <;> try simp_all
  all_goals
    intro n hn
    have hh := checked_add_some _ _ n hn
    simp only [Usize.ofNatCore_val_eq] at hh
    omega

@[step]
theorem max_size_loop_spec (pieces : Slice Piece) (size i : Usize) :
    max_size_loop pieces size i ⦃ result =>
      ∀ n, result = some n → n.val = size.val + maxSize (pieces.val.drop i.val) ⦄ := by
  unfold max_size_loop
  step*
  all_goals simp_all [maxSize]
  have hi : i.val < pieces.length := by simpa using ‹i < pieces.len›
  have hdrop := cons_drop pieces.val i.val hi
  rw [← hdrop]
  simp_all [maxSize, Nat.add_assoc]
termination_by pieces.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem max_size_spec (pieces : Slice Piece) :
    max_size pieces ⦃ result => ∀ n, result = some n → n.val = maxSize pieces.val ⦄ := by
  unfold max_size
  step*
  simp_all

def renderList : List Piece → Nat → List U32
  | [], _ => []
  | p :: ps, index =>
      match p.broken with
      | none => p.flat.val ++ p.item.val ++ renderList ps index
      | some b =>
          if index < ways ps then
            p.flat.val ++ p.item.val ++ renderList ps index
          else b.val ++ p.item.val ++ renderList ps (index - ways ps)

theorem renderList_size (pieces : List Piece) (index : Nat) :
    (renderList pieces index).length ≤ maxSize pieces := by
  induction pieces generalizing index with
  | nil => simp [renderList, maxSize]
  | cons p ps ih =>
      cases hb : p.broken with
      | none =>
          simpa [renderList, maxSize, hb, Vec.length, Nat.add_assoc] using
            Nat.add_le_add_left (ih index) (p.flat.length + p.item.length)
      | some b =>
        simp only [renderList, maxSize, hb]
        split
        · have := ih index
          simp only [List.length_append]
          simp only [Vec.length] at *
          have := Nat.le_max_left p.flat.length b.length
          omega
        · have := ih (index - ways ps)
          simp only [List.length_append]
          simp only [Vec.length] at *
          have := Nat.le_max_right p.flat.length b.length
          omega

def scan : List U32 → Nat → Nat → Nat → Nat × Nat
  | [], _, overflow, linefeeds => (overflow, linefeeds)
  | c :: cs, column, overflow, linefeeds =>
      if c = 10#u32 then scan cs 0 overflow (linefeeds + 1)
      else scan cs (column + 1) (overflow + if column + 1 > 100 then 1 else 0) linefeeds

def key (pieces : List Piece) (index : Nat) : Nat × Nat :=
  scan (renderList pieces index) 0 0 0

def keyLE (a : Nat × Nat) (i : Nat) (b : Nat × Nat) (j : Nat) : Prop :=
  a.1 ≤ b.1 ∧ (a.1 = b.1 → a.2 ≤ b.2) ∧
    (a.1 = b.1 → a.2 = b.2 → i ≤ j)

@[step]
theorem score_less_spec (a b : Score) :
    score_less a b ⦃ result =>
      result = decide (a.overflow.val < b.overflow.val ∨
        (a.overflow.val = b.overflow.val ∧ a.linefeeds.val < b.linefeeds.val)) ⦄ := by
  rw [score_less_correct]
  simp

inductive Preferred : List Piece → List U32 → Prop
  | nil : Preferred [] []
  | flat (p : Piece) {ps tail} :
      Preferred ps tail → Preferred (p :: ps) (p.flat.val ++ p.item.val ++ tail)
  | broken (p : Piece) (b : Vec U32) {ps tail} :
      p.broken = some b → Preferred ps tail →
      Preferred (p :: ps) (b.val ++ p.item.val ++ tail)

theorem renderList_preferred (pieces : List Piece) (index : Nat) :
    Preferred pieces (renderList pieces index) := by
  induction pieces generalizing index with
  | nil => exact .nil
  | cons p ps ih =>
      cases hb : p.broken with
      | none => simpa [renderList, hb] using Preferred.flat p (ih index)
      | some b =>
          simp only [renderList, hb]
          split
          · exact Preferred.flat p (ih index)
          · exact Preferred.broken p b hb (ih _)

theorem preferred_complete {pieces : List Piece} {text : List U32}
    (h : Preferred pieces text) :
    ∃ index, index < ways pieces ∧ renderList pieces index = text := by
  induction h with
  | nil => exact ⟨0, by simp [ways], rfl⟩
  | @flat p ps tail ht ih =>
      obtain ⟨i, hi, he⟩ := ih
      refine ⟨i, ?_, ?_⟩
      · simp only [ways]
        split <;> omega
      · cases hb : p.broken <;> simp [renderList, hb, hi, he]
  | @broken p b ps tail hb ht ih =>
      obtain ⟨i, hi, he⟩ := ih
      refine ⟨ways ps + i, ?_, ?_⟩
      · simp only [ways, hb, Option.isSome_some, ↓reduceIte]
        omega
      · have hn : ¬ways ps + i < ways ps := by omega
        simp [renderList, hb, hn, he]

def breakNumber : List Piece → Nat → Nat
  | [], _ => 0
  | p :: ps, index =>
      match p.broken with
      | none =>
          (if p.flat.val.contains 10#u32 then 2 ^ ps.length else 0) +
            breakNumber ps index
      | some _ =>
          if index < ways ps then breakNumber ps index
          else 2 ^ ps.length + breakNumber ps (index - ways ps)

theorem breakNumber_bound (pieces : List Piece) (index : Nat) :
    breakNumber pieces index < 2 ^ pieces.length := by
  induction pieces generalizing index with
  | nil => simp [breakNumber]
  | cons p ps ih =>
      cases hb : p.broken
      all_goals
        simp only [breakNumber, hb, List.length_cons, pow_succ]
        split
        all_goals
          have h₀ := ih index
          have h₁ := ih (index - ways ps)
          omega

theorem breakNumber_strictMono (pieces : List Piece) {i j : Nat}
    (hi : i < j) (hj : j < ways pieces) :
    breakNumber pieces i < breakNumber pieces j := by
  induction pieces generalizing i j with
  | nil => simp [ways] at hj; omega
  | cons p ps ih =>
      cases hb : p.broken with
      | none =>
          have hj' : j < ways ps := by simpa [ways, hb] using hj
          have hrec := ih hi hj'
          simp only [breakNumber, hb]
          omega
      | some b =>
          have hj' : j < 2 * ways ps := by simpa [ways, hb] using hj
          by_cases hif : i < ways ps
          · by_cases hjf : j < ways ps
            · simpa [breakNumber, hb, hif, hjf] using ih hi hjf
            · have hlow := breakNumber_bound ps i
              simp only [breakNumber, hb, hif, hjf, ↓reduceIte]
              omega
          · have hjf : ¬j < ways ps := by omega
            have hisub : i - ways ps < j - ways ps := by omega
            have hjsub : j - ways ps < ways ps := by omega
            have hrec := ih hisub hjsub
            simp only [breakNumber, hb, hif, hjf, ↓reduceIte]
            omega

theorem lex_head_le {α} {r : α → α → Prop} {a b : Nat × α}
    (h : Prod.Lex Nat.lt r a b) : a.1 ≤ b.1 := by
  cases h <;> simp_all
  omega

open CanonicalLeanSource in
theorem better_than_zero_has_zero (frontend : Frontend) (a b : Module)
    (hb : violations frontend b = 0) (h : Better frontend a b) :
    violations frontend a = 0 := by
  change Prod.Lex Nat.lt _ (rank frontend a) (rank frontend b) at h
  have hl := lex_head_le h
  change violations frontend a ≤ violations frontend b at hl
  omega

open CanonicalLeanSource in
theorem canonical_of_zero_minimum (frontend : Frontend) (best : Module)
    (accepted : Accepted frontend best)
    (zero : violations frontend best = 0)
    (minimal : ∀ other, Accepted frontend other → other.contents = best.contents →
      violations frontend other = 0 → ¬Better frontend other best) :
    Canonical frontend best := by
  refine ⟨accepted, ?_⟩
  intro other ha hc hb
  exact minimal other ha hc (better_than_zero_has_zero frontend other best zero hb) hb

end CanonicalProof
