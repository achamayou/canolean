import RankedOptimality

open Aeneas Aeneas.Std Result WP
open Aeneas.Std.alloc.vec
open canolean canonical_core ranked_core

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace CanonicalProof.Ranked

theorem table_drop (pieces : List Piece) (rows : List (Vec Score)) (i : Nat)
    (ht : TableGood pieces rows) (hi : i ≤ pieces.length) :
    TableGood (pieces.drop i) (rows.drop i) := by
  induction i generalizing pieces rows with
  | zero => simpa using ht
  | succ i ih =>
      cases pieces with
      | nil => simp at hi
      | cons p ps =>
          simpa [List.drop_tail] using ih ps rows.tail (table_tail p ps rows ht) (by simpa using hi)

theorem gap_size (p : Piece) (broken : Bool) (ha : allowed p broken) :
    (gap p broken).length + p.item.length ≤ maxSize [p] := by
  cases broken
  · cases hb : p.broken <;> simp [gap, maxSize, hb]
  · have hh := ha rfl
    cases hb : p.broken
    · simp [hb] at hh
    · simp [gap, hb, maxSize]

theorem trace_at (pieces : List Piece) (rows : List (Vec Score)) (i column : Nat)
    (hi : i < pieces.length) :
    trace (pieces.drop i) (rows.drop i) column =
      let chosen := policy pieces[i] column (rowAt rows (i + 1))
      let rest := trace (pieces.drop (i + 1)) (rows.drop (i + 1))
        (state pieces[i] chosen column).1
      (gap pieces[i] chosen ++ pieces[i].item.val ++ rest.1, chosen :: rest.2) := by
  have hd := cons_drop pieces i hi
  rw [← hd]
  simp only [trace, rowAt, List.getElem?_drop, List.tail_drop]

@[step]
theorem emit_piece_spec (p : Piece) (broken : Bool) (column : Usize)
    (hsize : maxSize [p] ≤ Usize.max) :
    emit_piece p broken column ⦃ result =>
      ∀ pair, result = some pair →
        pair.1.val = gap p broken ++ p.item.val ∧
        pair.2.val = (state p broken column.val).1 ⦄ := by
  unfold emit_piece
  cases broken <;> step*
  all_goals simp_all [Ranked.gap, Ranked.state, maxSize, Vec.length]
  all_goals try omega
  all_goals grind

@[step]
theorem emit_loop_spec
    (pieces : Slice Piece) (rows : Slice (Vec Score))
    (source : Vec U32) (breaks : Vec Bool) (column i : Usize) (valid : Bool)
    (ht : TableGood pieces.val rows.val)
    (hc : column.val < 101) (hi : i.val ≤ pieces.length)
    (hs : valid = true → source.length + maxSize (pieces.val.drop i.val) ≤ Usize.max)
    (hb : valid = true → breaks.length = i.val) :
    emit_loop pieces rows source breaks column i valid ⦃ output bits valid' =>
      valid' = true → valid = true ∧
        output.val = source.val ++ (trace (pieces.val.drop i.val) (rows.val.drop i.val) column.val).1 ∧
        bits.val = breaks.val ++ (trace (pieces.val.drop i.val) (rows.val.drop i.val) column.val).2 ⦄ := by
  unfold emit_loop
  step*
  all_goals simp_all [trace]
  cases o with
  | none =>
      step*
  | some pair =>
      rcases pair with ⟨score, broken⟩
      step*
      all_goals simp_all
      all_goals
        have hlt : i.val < pieces.val.length := by simpa using ‹i < pieces.len›
        have hlen : rows.val.length = pieces.val.length + 1 := ht.1
        have hir : i.val + 1 < rows.val.length := by omega
        have hpol : broken = policy pieces.val[i.val] column.val rows.val[i.val + 1].val := by
          cases broken
          · exact ((o_post score).1 rfl rfl).1.symm
          · exact ((o_post score).2 rfl rfl).1.symm
        have ha : allowed pieces.val[i.val] broken := by
          rw [hpol]
          exact policy_allowed _ _ _
        have hgs := gap_size pieces.val[i.val] broken ha
        have hd := cons_drop pieces.val i.val hlt
        have hmaxeq : maxSize (pieces.val.drop i.val) =
            maxSize [pieces.val[i.val]] + maxSize (pieces.val.drop (i.val + 1)) := by
          rw [← hd]
          simp only [maxSize, Nat.add_zero, Nat.add_assoc]
        have hbudget := hs
        rw [hmaxeq] at hbudget
        simp only [Vec.length] at hgs
        first
        | solve | omega
        | solve
          | rw [← hd] at hs
            simp only [maxSize, Nat.add_zero] at hs hgs
            omega
        | have hr : rowAt rows.val (i.val + 1) = rows.val[i.val + 1].val := by
            simp [rowAt, hir]
          have hh := trace_at pieces.val rows.val i.val column.val hlt
          rw [hr, ← hpol] at hh
          rw [hh]
          simp [List.append_assoc]
      first
      | have hlt : i.val < pieces.length := by simpa using ‹i < pieces.len›
        have hd := cons_drop pieces.val i.val hlt
        rw [← hd] at hs
        simp only [maxSize] at hs ⊢
        omega
      |
        cases x with
        | none =>
            step*
        | some pair =>
            rcases pair with ⟨text, next_column⟩
            step*
            all_goals simp_all
            all_goals first
            | solve | omega
            | have hc' := capScan_bound
                (gap pieces.val[i.val] (policy pieces.val[i.val] column.val rows.val[i.val + 1].val)
                  ++ pieces.val[i.val].item.val) column.val 0 0 (by omega)
              dsimp [state]
              omega
termination_by pieces.length - i.val
decreasing_by
  all_goals
    have hlt : i.val < pieces.length := by simpa using ‹i < pieces.len›
    scalar_decr_tac

theorem emit_success (pieces : Slice Piece) (rows : Slice (Vec Score))
    (output : Vec U32) (bits : Vec Bool)
    (h : ranked_core.emit pieces rows = ok (some (output, bits))) :
    TableGood pieces.val rows.val ∧
      output.val = (trace pieces.val rows.val 0).1 ∧
      bits.val = (trace pieces.val rows.val 0).2 := by
  unfold ranked_core.emit at h
  obtain ⟨sizeResult, hm, hr⟩ := bind_success h
  cases sizeResult with
  | none => simp [core.option.Option.is_none] at hr
  | some size =>
      have hsize : maxSize pieces.val ≤ Usize.max := by
        have he : size.val = maxSize pieces.val := by
          have he := max_size_spec pieces
          simpa [hm] using he
        scalar_tac
      simp only [core.option.Option.is_none] at hr
      obtain ⟨verified, hv, hr⟩ := bind_success hr
      cases verified with
      | false => simp at hr
      | true =>
          have ht : TableGood pieces.val rows.val := by
            have hh := verify_spec pieces rows
            simpa [hv] using hh
          obtain ⟨⟨source, breaks, valid⟩, hloop, hret⟩ := bind_success hr
          have hs := emit_loop_spec pieces rows (Vec.new U32) (Vec.new Bool)
            0#usize 0#usize true ht (by simp) (by simp) (by simpa using hsize) (by simp)
          cases valid with
          | false => simp at hret
          | true =>
              have he : source = output ∧ breaks = bits := by simpa using hret
              exact ⟨ht, by simpa [hloop, he.1, he.2] using hs⟩

open CanonicalLeanSource in
theorem ranked_emitter_canonical (frontend : Frontend) (contents : Contents)
    (pieces : Slice Piece) (rows : Slice (Vec Score))
    (output : Vec U32) (bits : Vec Bool) (source : String)
    (hprofile : Encoding pieces.val (roleRows frontend contents))
    (hemit : ranked_core.emit pieces rows = ok (some (output, bits)))
    (hsource : encode source = output.val)
    (hparse : AdmissibleAt frontend contents pieces.val (optIndex pieces.val rows.val 0)) :
    CanonicalSource frontend contents source := by
  have hr := emit_success pieces rows output bits hemit
  exact ranked_canonical frontend contents pieces.val rows.val source hprofile hr.1
    (hsource.trans hr.2.1) hparse

#print axioms ranked_emitter_canonical

end CanonicalProof.Ranked
