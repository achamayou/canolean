import RankedProofs

open Aeneas Aeneas.Std Result WP
open Aeneas.Std.alloc.vec
open canolean canonical_core ranked_core

set_option maxHeartbeats 4000000

namespace CanonicalProof.Ranked

def keyAt (pieces : List Piece) (index column : Nat) : Cost :=
  (capScan (renderList pieces index) column 0 0).2

def state (p : Piece) (broken : Bool) (column : Nat) : Nat × Cost :=
  capScan (gap p broken ++ p.item.val) column 0 0

def plus (a b : Cost) : Cost := (a.1 + b.1, a.2 + b.2)

theorem edge_eq (p : Piece) (broken : Bool) (column : Nat) (next : List Score) :
    edge p broken column next =
      plus (state p broken column).2 (nextCost next (state p broken column).1) := rfl

def branchIndex (_p : Piece) (ps : List Piece) (broken : Bool) (tail : Nat) : Nat :=
  if broken then ways ps + tail else tail

theorem branchIndex_spec (p : Piece) (ps : List Piece) (broken : Bool) (tail column : Nat)
    (ha : allowed p broken) (hi : tail < ways ps) :
    branchIndex p ps broken tail < ways (p :: ps) ∧
      renderList (p :: ps) (branchIndex p ps broken tail) =
        gap p broken ++ p.item.val ++ renderList ps tail ∧
      keyAt (p :: ps) (branchIndex p ps broken tail) column =
        plus (state p broken column).2 (keyAt ps tail (state p broken column).1) := by
  have hr : branchIndex p ps broken tail < ways (p :: ps) ∧
      renderList (p :: ps) (branchIndex p ps broken tail) =
        gap p broken ++ p.item.val ++ renderList ps tail := by
    cases broken
    · cases hb : p.broken <;> simp_all [branchIndex, ways, renderList, gap]
      omega
    · have hp := ha rfl
      cases hb : p.broken
      · simp [hb] at hp
      · simp_all [branchIndex, ways, renderList, gap]
        omega
  refine ⟨hr.1, hr.2, ?_⟩
  unfold keyAt
  rw [hr.2]
  rw [capScan_append]
  have hh := capScan_shift (renderList ps tail) (state p broken column).1 0 0
    (state p broken column).2.1 (state p broken column).2.2
  simpa [state, plus, Nat.add_comm] using congrArg Prod.snd hh

theorem policy_allowed (p : Piece) (column : Nat) (next : List Score) :
    allowed p (policy p column next) := by
  simp [allowed, policy]
  intro h _
  exact h

def optIndex : List Piece → List (Vec Score) → Nat → Nat
  | [], _, _ => 0
  | p :: ps, rows, column =>
      let chosen := policy p column (rowAt rows 1)
      branchIndex p ps chosen (optIndex ps rows.tail (state p chosen column).1)

theorem table_tail (p : Piece) (ps : List Piece) (rows : List (Vec Score))
    (h : TableGood (p :: ps) rows) : TableGood ps rows.tail := by
  obtain ⟨hlen, hlast, hzero, hrows⟩ := h
  have hr : 0 < rows.length := by simp at hlen; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [List.length_tail, hlen]
  · simpa [rowAt, List.getElem?_tail, Nat.add_comm] using hlast
  · intro c hc
    simpa [rowAt, List.getElem?_tail, Nat.add_comm] using hzero c hc
  · intro i hi
    have hh := hrows (i + 1) (by simp; omega)
    change RowGood ps[i] (rowAt rows (i + 1)) (rowAt rows (i + 1 + 1)) at hh
    simpa [rowAt, List.getElem?_tail, Nat.add_assoc] using hh

theorem table_head (p : Piece) (ps : List Piece) (rows : List (Vec Score))
    (h : TableGood (p :: ps) rows) :
    RowGood p (rowAt rows 0) (rowAt rows.tail 0) := by
  have hh := h.2.2.2 0 (by simp)
  change RowGood p (rowAt rows 0) (rowAt rows 1) at hh
  simpa [rowAt, List.getElem?_tail] using hh

theorem tail_row (rows : List (Vec Score)) :
    rowAt rows.tail 0 = rowAt rows 1 := by simp [rowAt, List.getElem?_tail]

theorem policy_cost_le (p : Piece) (column : Nat) (next : List Score) (other : Bool)
    (ha : allowed p other) :
    (optimum p column next).1 ≤ (edge p other column next).1 ∧
      ((optimum p column next).1 = (edge p other column next).1 →
        (optimum p column next).2 ≤ (edge p other column next).2) ∧
      ((optimum p column next) = edge p other column next →
        (policy p column next = true → other = true)) := by
  by_cases hp : policy p column next = true
  · have hl : less (edge p true column next) (edge p false column next) := by
      have hh : p.broken.isSome = true ∧
          less (edge p true column next) (edge p false column next) := by
        simpa only [policy, Bool.and_eq_true, decide_eq_true_eq] using hp
      exact hh.2
    cases other with
    | true => simp [optimum, hp]
    | false =>
        simp only [optimum, hp]
        unfold less at hl
        refine ⟨by omega, ?_, ?_⟩
        · intro he; omega
        · intro he _
          have h₁ := congrArg Prod.fst he
          have h₂ := congrArg Prod.snd he
          have hf : False := by omega
          exact hf.elim
  · have hpf : policy p column next = false := by simpa using hp
    cases other with
    | false => simp [optimum, hpf]
    | true =>
        have hb := ha rfl
        have hl : ¬less (edge p true column next) (edge p false column next) := by
          simpa [policy, hb] using hp
        simp only [optimum, hpf]
        simp_all [less]

theorem strict_then_le (a b d : Cost) (i j : Nat)
    (hab : a.1 ≤ b.1 ∧ (a.1 = b.1 → a.2 ≤ b.2)) (hne : a ≠ b)
    (hbd : b.1 ≤ d.1 ∧ (b.1 = d.1 → b.2 ≤ d.2)) : keyLE a i d j := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  rcases d with ⟨d₁, d₂⟩
  have hn : ¬(a₁ = b₁ ∧ a₂ = b₂) := by
    intro hh
    exact hne (Prod.ext hh.1 hh.2)
  simp only [keyLE] at *
  omega

theorem optimum_index (pieces : List Piece) (rows : List (Vec Score)) (column : Nat)
    (ht : TableGood pieces rows) (hc : column < 101) :
    optIndex pieces rows column < ways pieces ∧
      nextCost (rowAt rows 0) column = keyAt pieces (optIndex pieces rows column) column ∧
      ∀ j, j < ways pieces →
        keyLE (keyAt pieces (optIndex pieces rows column) column) (optIndex pieces rows column)
          (keyAt pieces j column) j := by
  induction pieces generalizing rows column with
  | nil =>
      have hh := ht.2.2.1 column hc
      simp_all [optIndex, ways, keyAt, renderList, capScan, keyLE]
  | cons p ps ih =>
      have tail := table_tail p ps rows ht
      have head := table_head p ps rows ht
      let chosen := policy p column (rowAt rows 1)
      let c := (state p chosen column).1
      have hcb : c < 101 := by
        have hb := capScan_bound (gap p chosen ++ p.item.val) column 0 0 (by omega)
        dsimp [c, state]
        omega
      have hm := ih rows.tail c tail hcb
      have hr := branchIndex_spec p ps chosen (optIndex ps rows.tail c) column
        (policy_allowed p column (rowAt rows 1)) hm.1
      have hscore : nextCost (rowAt rows 0) column =
          keyAt (p :: ps) (optIndex (p :: ps) rows column) column := by
        change nextCost (rowAt rows 0) column =
          keyAt (p :: ps) (branchIndex p ps chosen (optIndex ps rows.tail c)) column
        rw [hr.2.2]
        have hh := head.2.2 column hc
        rw [tail_row] at hh
        rw [hh]
        change plus (state p chosen column).2 (nextCost (rowAt rows 1) c) = _
        rw [← tail_row, hm.2.1]
      refine ⟨hr.1, hscore, ?_⟩
      intro j hj
      change keyLE (keyAt (p :: ps) (branchIndex p ps chosen (optIndex ps rows.tail c)) column)
        (branchIndex p ps chosen (optIndex ps rows.tail c)) (keyAt (p :: ps) j column) j
      cases hb : p.broken with
      | none =>
          have hchosen : chosen = false := by simp [chosen, policy, hb]
          have hj' : j < ways ps := by simpa [ways, hb] using hj
          have hrec := hm.2.2 j hj'
          have hjr := branchIndex_spec p ps false j column (by simp [allowed]) hj'
          simp only [branchIndex, Bool.false_eq_true, ↓reduceIte] at hjr
          rw [hr.2.2, hjr.2.2]
          simp only [c, hchosen, keyLE, plus, branchIndex, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
          omega
      | some b =>
          have hj' : j < 2 * ways ps := by simpa [ways, hb] using hj
          let other := !(decide (j < ways ps))
          have ha : allowed p other := by simp [allowed, hb]
          have hjtail : (if j < ways ps then j else j - ways ps) < ways ps := by split <;> omega
          let jt := if j < ways ps then j else j - ways ps
          let oc := (state p other column).1
          have hoc : oc < 101 := by
            have h := capScan_bound (gap p other ++ p.item.val) column 0 0 (by omega)
            dsimp [oc, state]
            omega
          have ho := ih rows.tail oc tail hoc
          have hrec := ho.2.2 jt hjtail
          have hpolicy := policy_cost_le p column (rowAt rows 1) other ha
          have hjr := branchIndex_spec p ps other jt column ha hjtail
          have hji : branchIndex p ps other jt = j := by
            dsimp [other, jt, branchIndex]
            by_cases h : j < ways ps <;> simp [h]
            omega
          rw [hji] at hjr
          rw [hr.2.2, hjr.2.2]
          change
            (plus (state p chosen column).2 (nextCost (rowAt rows 1) c)).1 ≤
              (plus (state p other column).2 (nextCost (rowAt rows 1) oc)).1 ∧
            ((plus (state p chosen column).2 (nextCost (rowAt rows 1) c)).1 =
              (plus (state p other column).2 (nextCost (rowAt rows 1) oc)).1 →
              (plus (state p chosen column).2 (nextCost (rowAt rows 1) c)).2 ≤
                (plus (state p other column).2 (nextCost (rowAt rows 1) oc)).2) ∧
            (plus (state p chosen column).2 (nextCost (rowAt rows 1) c) =
              plus (state p other column).2 (nextCost (rowAt rows 1) oc) →
              chosen = true → other = true) at hpolicy
          rw [← tail_row, hm.2.1, ho.2.1] at hpolicy
          cases hch : chosen <;> cases hot : other
          all_goals
            simp only [c, oc, hch, hot, keyLE, plus, branchIndex,
              Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hpolicy hrec hji hm ⊢
            simp only [true_implies, false_implies, implies_true] at hpolicy
            try omega
          let a := plus (state p true column).2
            (keyAt ps (optIndex ps rows.tail (state p true column).1) (state p true column).1)
          let b := plus (state p false column).2
            (keyAt ps (optIndex ps rows.tail (state p false column).1) (state p false column).1)
          let d := plus (state p false column).2 (keyAt ps jt (state p false column).1)
          have hab : a.1 ≤ b.1 ∧ (a.1 = b.1 → a.2 ≤ b.2) := ⟨hpolicy.1, hpolicy.2.1⟩
          have hne : a ≠ b := by
            intro he
            exact hpolicy.2.2 ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
          have hbd : b.1 ≤ d.1 ∧ (b.1 = d.1 → b.2 ≤ d.2) := by
            dsimp [b, d, plus]
            constructor
            · omega
            · intro he; omega
          exact strict_then_le a b d _ _ hab hne hbd

def trace : List Piece → List (Vec Score) → Nat → List U32 × List Bool
  | [], _, _ => ([], [])
  | p :: ps, rows, column =>
      let chosen := policy p column (rowAt rows 1)
      let rest := trace ps rows.tail (state p chosen column).1
      (gap p chosen ++ p.item.val ++ rest.1, chosen :: rest.2)

theorem optIndex_bound (pieces : List Piece) (rows : List (Vec Score)) (column : Nat) :
    optIndex pieces rows column < ways pieces := by
  induction pieces generalizing rows column with
  | nil => simp [optIndex, ways]
  | cons p ps ih =>
      exact (branchIndex_spec p ps _ _ column (policy_allowed p column _)
        (ih rows.tail _)).1

theorem trace_text (pieces : List Piece) (rows : List (Vec Score)) (column : Nat) :
    (trace pieces rows column).1 = renderList pieces (optIndex pieces rows column) := by
  induction pieces generalizing rows column with
  | nil => rfl
  | cons p ps ih =>
      have h := branchIndex_spec p ps (policy p column (rowAt rows 1))
        (optIndex ps rows.tail (state p (policy p column (rowAt rows 1)) column).1) column
        (policy_allowed p column _) (optIndex_bound ps rows.tail _)
      simpa only [trace, optIndex, ih] using h.2.1.symm

theorem trace_size (pieces : List Piece) (rows : List (Vec Score)) (column : Nat) :
    (trace pieces rows column).1.length ≤ maxSize pieces := by
  rw [trace_text]
  exact renderList_size pieces _

theorem capScan_matches_scan (xs : List U32) (column ov lf : Nat) :
    (capScan xs (min column 100) ov lf).2 = scan xs column ov lf := by
  induction xs generalizing column ov lf with
  | nil => rfl
  | cons c cs ih =>
      simp only [capScan, scan]
      split
      · exact ih 0 ov (lf + 1)
      · by_cases hc : 100 ≤ column
        · have hm : min column 100 = 100 := by omega
          have hn : min (column + 1) 100 = 100 := by omega
          have hinc : (if column + 1 > 100 then 1 else 0) = 1 := by simp; omega
          simpa only [hm, ↓reduceIte, hinc, hn] using ih (column + 1) (ov + 1) lf
        · have hm : min column 100 = column := by omega
          have hn : min (column + 1) 100 = column + 1 := by omega
          have hne : column ≠ 100 := by omega
          have hinc : (if column + 1 > 100 then 1 else 0) = 0 := by simp; omega
          simpa only [hm, hne, ↓reduceIte, hinc, Nat.add_zero, hn] using ih (column + 1) ov lf

theorem keyAt_zero (pieces : List Piece) (index : Nat) :
    keyAt pieces index 0 = key pieces index := by
  exact capScan_matches_scan _ 0 0 0

open CanonicalLeanSource in
theorem ranked_canonical (frontend : Frontend) (contents : Contents)
    (pieces : List Piece) (rows : List (Vec Score)) (output : String)
    (hprofile : Encoding pieces (roleRows frontend contents))
    (htable : TableGood pieces rows)
    (houtput : encode output = (trace pieces rows 0).1)
    (hparse : AdmissibleAt frontend contents pieces (optIndex pieces rows 0)) :
    CanonicalSource frontend contents output := by
  obtain ⟨m, hm, hc, hg⟩ := hparse
  have hi := optimum_index pieces rows 0 htable (by omega)
  have htext : encode output = renderList pieces (optIndex pieces rows 0) := by
    rw [houtput, trace_text]
  have hs : output = m.source := by
    apply encode_injective
    rw [htext, renderList_glue hprofile, rows_texts,
      ← source_of_gaps frontend contents pieces m (optIndex pieces rows 0) hc hg]
  have hz : violations frontend m = 0 := by
    apply (violations_zero_iff_choices frontend m).mpr
    simpa [hc, hg] using gapsAt_choices hprofile (optIndex pieces rows 0)
  refine ⟨m, hc, hs.symm, ?_⟩
  apply canonical_of_zero_minimum frontend m hm hz
  intro other ha hcontents hzero hbetter
  have hc' : other.contents = contents := hcontents.trans hc
  have hchoices : Choices (roleRows frontend contents) other.gaps := by
    simpa [hc'] using (violations_zero_iff_choices frontend other).mp hzero
  obtain ⟨index, hb, hgi⟩ := gapsAt_complete hprofile hchoices
  have hk := hi.2.2 index hb
  rw [keyAt_zero, keyAt_zero] at hk
  change Prod.Lex Nat.lt (Prod.Lex Nat.lt (Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)))
    (rank frontend other) (rank frontend m) at hbetter
  rw [rank_of_module frontend contents pieces hprofile other index hc' hgi.symm hzero,
    rank_of_module frontend contents pieces hprofile m (optIndex pieces rows 0) hc hg hz] at hbetter
  exact keyLE_not_rankBetter pieces (optIndex pieces rows 0) index hb
    (fun n => sourceCode (sourceAt frontend contents pieces n)) hk hbetter

end CanonicalProof.Ranked
