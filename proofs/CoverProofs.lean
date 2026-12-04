import LayoutProofs
import RankedEmitter

/-!
# Soundness of `layout_core::cover_verified`

Proves that when `layout_core::cover_verified` returns `true` for an unmodified
`original` piece list, a `repaired` piece list, its emitted optimum
`(winner_rows, winner_bits)`, necessary clauses `necessary`, and a cover tree
`(tables, steps)`:

1. `repaired` refines `original` (every layout of `repaired` is a zero-violation
   layout of `original`).
2. Every accepted zero-violation layout of `original` is either inside
   `repaired`, refuted by a clause in `necessary`, or strictly outranked by the
   emitted optimum of `repaired`.
-/

open Aeneas Aeneas.Std Result WP
open Aeneas.Std.alloc.vec
open canolean canonical_core layout_core
open CanonicalLeanSource CanonicalLeanSource.Layout

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace CanonicalProof.Cover

open CanonicalProof.Layout

/-- Exact structural equality of two pieces' scalar payloads. -/
def PieceEq (a b : Piece) : Prop :=
  a.flat.val = b.flat.val ∧ a.item.val = b.item.val ∧
    ((a.broken = none ∧ b.broken = none) ∨
      ∃ oa ob, a.broken = some oa ∧ b.broken = some ob ∧ oa.val = ob.val)

/-- `rep` refines `orig`: same item, and its separator options are a non-empty
    subset of `orig`'s separator options. -/
def PieceRefines (orig rep : Piece) : Prop :=
  PieceEq orig rep ∨
    (orig.item.val = rep.item.val ∧ rep.broken = none ∧
      ∃ ob, orig.broken = some ob ∧ (rep.flat.val = orig.flat.val ∨ rep.flat.val = ob.val))

theorem pieceEq_symm {a b : Piece} (h : PieceEq a b) : PieceEq b a := by
  rcases h with ⟨hf, hi, hb⟩
  refine ⟨hf.symm, hi.symm, ?_⟩
  rcases hb with ⟨h1, h2⟩ | ⟨oa, ob, h1, h2, h3⟩
  · exact .inl ⟨h2, h1⟩
  · exact .inr ⟨ob, oa, h2, h1, h3.symm⟩

theorem pieceEq_opt {a b : Piece} (h : PieceEq a b) (s : Feeds) :
    Opt a s ↔ Opt b s := by
  rcases h with ⟨hf, _, hb⟩
  rcases hb with ⟨h1, h2⟩ | ⟨oa, ob, h1, h2, h3⟩
  · simp [Opt, hf, h1, h2]
  · simp [Opt, hf, h1, h2, h3]

@[step]
theorem eq_scalars_loop_spec (a b : Slice U32) (same : Bool) (i : Usize)
    (hlen : a.val.length = b.val.length) (hi : i.val ≤ a.val.length) :
    eq_scalars_loop a b same i ⦃ r =>
      r = true → same = true ∧ ∀ j (hj : j < a.val.length) (hjb : j < b.val.length),
        i.val ≤ j → a.val[j] = b.val[j] ⦄ := by
  unfold eq_scalars_loop
  step*
termination_by a.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem eq_scalars_spec (a b : Slice U32) :
    eq_scalars a b ⦃ r => r = true → a.val = b.val ⦄ := by
  unfold eq_scalars
  step*
  apply List.ext_getElem (by scalar_tac)
  intro j hj1 hj2
  exact r_post r_post1 j hj1 hj2 (Nat.zero_le _)

@[step]
theorem copy_scalars_loop_spec (xs : Slice U32) (out : Vec U32) (i : Usize)
    (hi : i.val ≤ xs.val.length) (hcap : out.val.length + (xs.val.length - i.val) ≤ Usize.max) :
    copy_scalars_loop xs out i ⦃ r => r.val = out.val ++ xs.val.drop i.val ⦄ := by
  unfold copy_scalars_loop
  step*
  · have hlt : i.val < xs.val.length := by scalar_tac
    simp [out1_post, i3_post]
    omega
  · have hlt : i.val < xs.val.length := by scalar_tac
    have hd : xs.val.drop i.val = xs.val[i.val] :: xs.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [r_post, hd]
    simp [out1_post, i2_post, i3_post, List.append_assoc]
  · have he : xs.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by scalar_tac)
    simp [he]
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem copy_scalars_spec (xs : Slice U32) :
    copy_scalars xs ⦃ r => r.val = xs.val ⦄ := by
  unfold copy_scalars
  step*
  simp_all

@[step]
theorem copy_piece_spec (piece : Piece) :
    copy_piece piece ⦃ r => PieceEq piece r ⦄ := by
  unfold copy_piece
  cases hb : piece.broken with
  | none =>
      step*
      exact ⟨by simpa [deref_val] using v_post.symm,
        by simpa [deref_val] using v1_post.symm, .inl ⟨hb, rfl⟩⟩
  | some b =>
      step*
      exact ⟨by simpa [deref_val] using v_post.symm,
        by simpa [deref_val] using v1_post.symm,
        .inr ⟨b, _, hb, rfl, by simpa [deref_val] using x_post.symm⟩⟩

@[step]
theorem refines_piece_spec (orig rep : Piece) :
    refines_piece orig rep ⦃ kind =>
      (kind = 1#u8 → PieceEq orig rep) ∧
      (kind ≠ 0#u8 → PieceRefines orig rep) ⦄ := by
  unfold refines_piece
  cases ho : orig.broken <;> cases hr : rep.broken
  all_goals step*
  all_goals constructor
  all_goals intro hk
  all_goals first
    | (exfalso; revert hk; decide)
    | exact ⟨by simpa [deref_val] using b1_post (by assumption),
        by simpa [deref_val] using b_post (by assumption), .inl ⟨ho, hr⟩⟩
    | exact .inl ⟨by simpa [deref_val] using b1_post (by assumption),
        by simpa [deref_val] using b_post (by assumption), .inl ⟨ho, hr⟩⟩
    | exact .inr ⟨by simpa [deref_val] using b_post (by assumption), hr, _, ho,
        .inl (by simpa [deref_val] using (b1_post (by assumption)).symm)⟩
    | exact .inr ⟨by simpa [deref_val] using b_post (by assumption), hr, _, ho,
        .inr (by simpa [deref_val] using (b2_post (by assumption)).symm)⟩
    | exact ⟨by simpa [deref_val] using b1_post (by assumption),
        by simpa [deref_val] using b_post (by assumption),
        .inr ⟨_, _, ho, hr, by simpa [deref_val] using b2_post (by assumption)⟩⟩
    | exact .inl ⟨by simpa [deref_val] using b1_post (by assumption),
        by simpa [deref_val] using b_post (by assumption),
        .inr ⟨_, _, ho, hr, by simpa [deref_val] using b2_post (by assumption)⟩⟩

@[step]
theorem eq_pieces_loop_spec (a b : Slice Piece) (same : Bool) (i : Usize)
    (hlen : a.val.length = b.val.length) (hi : i.val ≤ a.val.length) :
    eq_pieces_loop a b same i ⦃ r =>
      r = true → same = true ∧ ∀ j (hj : j < a.val.length) (hjb : j < b.val.length),
        i.val ≤ j → PieceEq a.val[j] b.val[j] ⦄ := by
  unfold eq_pieces_loop
  step*
termination_by a.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem eq_pieces_spec (a b : Slice Piece) :
    eq_pieces a b ⦃ r =>
      r = true → a.val.length = b.val.length ∧
        ∀ j (hj : j < a.val.length) (hjb : j < b.val.length), PieceEq a.val[j] b.val[j] ⦄ := by
  unfold eq_pieces
  step*

@[step]
theorem refines_all_loop_spec (original repaired : Slice Piece) (ok1 : Bool) (i : Usize)
    (hlen : original.val.length = repaired.val.length) (hi : i.val ≤ original.val.length) :
    refines_all_loop original repaired ok1 i ⦃ r =>
      r = true → ok1 = true ∧ ∀ j (hj : j < original.val.length) (hjr : j < repaired.val.length),
        i.val ≤ j → PieceRefines original.val[j] repaired.val[j] ⦄ := by
  unfold refines_all_loop
  step*
termination_by original.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem refines_all_spec (original repaired : Slice Piece) :
    refines_all original repaired ⦃ r =>
      r = true → original.val.length = repaired.val.length ∧
        ∀ j (hj : j < original.val.length) (hjr : j < repaired.val.length),
          PieceRefines original.val[j] repaired.val[j] ⦄ := by
  unfold refines_all
  step*

/-- The piece list produced by fixing boundary `k` of `pieces` to `flat` or `broken`. -/
def FixedAt (pieces : List Piece) (k : Nat) (useBroken : Bool) (out : List Piece) : Prop :=
  out.length = pieces.length ∧
    ∀ j (hj : j < pieces.length) (hjo : j < out.length),
      if j = k then
        out[j].item.val = pieces[j].item.val ∧
        out[j].broken = none ∧
        (useBroken = false → out[j].flat.val = pieces[j].flat.val) ∧
        (useBroken = true → ∀ b, pieces[j].broken = some b → out[j].flat.val = b.val)
      else
        PieceEq pieces[j] out[j]

def FixedPrefix (pieces : List Piece) (k : Nat) (useBroken : Bool) (out : List Piece) (n : Nat) :
    Prop :=
  out.length = n ∧
    ∀ j (hj : j < n) (hjp : j < pieces.length) (hjo : j < out.length),
      if j = k then
        out[j].item.val = pieces[j].item.val ∧
        out[j].broken = none ∧
        (useBroken = false → out[j].flat.val = pieces[j].flat.val) ∧
        (useBroken = true → ∀ b, pieces[j].broken = some b → out[j].flat.val = b.val)
      else
        PieceEq pieces[j] out[j]

theorem fixedPrefix_push (pieces : List Piece) (k : Nat) (useBroken : Bool)
    (out : List Piece) (i : Nat) (elem : Piece)
    (hi : i < pieces.length)
    (hpre : FixedPrefix pieces k useBroken out i)
    (helem :
      if i = k then
        elem.item.val = pieces[i].item.val ∧
        elem.broken = none ∧
        (useBroken = false → elem.flat.val = pieces[i].flat.val) ∧
        (useBroken = true → ∀ b, pieces[i].broken = some b → elem.flat.val = b.val)
      else
        PieceEq pieces[i] elem) :
    FixedPrefix pieces k useBroken (out ++ [elem]) (i + 1) := by
  have hlen : out.length = i := hpre.1
  refine ⟨by simp [hlen], fun j hj hjp hjo => ?_⟩
  by_cases hji : j < i
  · have hget : (out ++ [elem])[j] = out[j]'(by omega) :=
      List.getElem_append_left (by omega)
    simpa [hget] using hpre.2 j hji hjp (by omega)
  · have hje : j = i := by omega
    subst j
    have hget : (out ++ [elem])[i] = elem := by simp [hlen]
    simpa [hget] using helem

@[step]
theorem fix_piece_loop_spec (pieces : Slice Piece) (k : Usize) (use_broken : Bool)
    (out : Vec Piece) (i : Usize)
    (hi : i.val ≤ pieces.val.length)
    (hpre : FixedPrefix pieces.val k.val use_broken out.val i.val)
    (hcap : out.val.length + (pieces.val.length - i.val) ≤ Usize.max) :
    fix_piece_loop pieces k use_broken out i ⦃ r =>
      FixedAt pieces.val k.val use_broken r.val ⦄ := by
  unfold fix_piece_loop
  dsimp only
  split
  · split
    · cases use_broken
      · simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨ p, p_post ⟩
        step as ⟨ gap, gap_post ⟩
        step as ⟨ p1, p1_post ⟩
        step as ⟨ v, v_post ⟩
        step as ⟨ out1, out1_post ⟩
        step as ⟨ i2, i2_post ⟩
        step*
        · rw [out1_post, i2_post]
          apply fixedPrefix_push pieces.val k.val false out.val i.val _ (by scalar_tac) hpre
          have hikv : i.val = k.val := by scalar_tac
          have hp : pieces.val[i.val]'(by scalar_tac) = p := by simpa using p_post.symm
          have hp1p : p1 = p := by rw [p1_post, ← p_post]
          simp only [hikv, ↓reduceIte]
          simp [← hikv, hp, hp1p, deref_val, gap_post, v_post]
        · have hlt : i.val < pieces.val.length := by scalar_tac
          simp [out1_post, i2_post]; omega
      · simp only [↓reduceIte]
        step as ⟨ p, p_post ⟩
        cases hb : p.broken with
        | none =>
            step as ⟨ gap, gap_post ⟩
            step as ⟨ p1, p1_post ⟩
            step as ⟨ v, v_post ⟩
            step as ⟨ out1, out1_post ⟩
            step as ⟨ i2, i2_post ⟩
            step*
            · rw [out1_post, i2_post]
              apply fixedPrefix_push pieces.val k.val true out.val i.val _ (by scalar_tac) hpre
              have hikv : i.val = k.val := by scalar_tac
              have hp : pieces.val[i.val]'(by scalar_tac) = p := by simpa using p_post.symm
              have hp1p : p1 = p := by rw [p1_post, ← p_post]
              simp only [hikv, ↓reduceIte]
              simp [← hikv, hp, hp1p, hb, deref_val, v_post]
            · have hlt : i.val < pieces.val.length := by scalar_tac
              simp [out1_post, i2_post]; omega
        | some ob =>
            step as ⟨ gap, gap_post ⟩
            step as ⟨ p1, p1_post ⟩
            step as ⟨ v, v_post ⟩
            step as ⟨ out1, out1_post ⟩
            step as ⟨ i2, i2_post ⟩
            step*
            · rw [out1_post, i2_post]
              apply fixedPrefix_push pieces.val k.val true out.val i.val _ (by scalar_tac) hpre
              have hikv : i.val = k.val := by scalar_tac
              have hp : pieces.val[i.val]'(by scalar_tac) = p := by simpa using p_post.symm
              have hp1p : p1 = p := by rw [p1_post, ← p_post]
              simp only [hikv, ↓reduceIte]
              simp [← hikv, hp, hp1p, hb, deref_val, gap_post, v_post]
            · have hlt : i.val < pieces.val.length := by scalar_tac
              simp [out1_post, i2_post]; omega
    · step as ⟨ p, p_post ⟩
      step as ⟨ p1, p1_post ⟩
      step as ⟨ out1, out1_post ⟩
      step as ⟨ i2, i2_post ⟩
      step*
      · rw [out1_post, i2_post]
        apply fixedPrefix_push pieces.val k.val use_broken out.val i.val _ (by scalar_tac) hpre
        have hne : i.val ≠ k.val := by scalar_tac
        have hp : pieces.val[i.val]'(by scalar_tac) = p := by simpa using p_post.symm
        simp [hne, hp, p1_post]
      · have hlt : i.val < pieces.val.length := by scalar_tac
        simp [out1_post, i2_post]; omega
  · step*
    have heq : i.val = pieces.val.length := by scalar_tac
    refine ⟨by rw [hpre.1, heq], fun j hj hjo => hpre.2 j (by omega) hj hjo⟩
termination_by pieces.val.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem fix_piece_spec (pieces : Slice Piece) (k : Usize) (use_broken : Bool) :
    fix_piece pieces k use_broken ⦃ r => FixedAt pieces.val k.val use_broken r.val ⦄ := by
  unfold fix_piece
  step*
  refine ⟨by simp, fun j hj => by scalar_tac⟩

@[step]
theorem falsified_spec (pieces : Slice Piece) (limits : Slice Columns) (atom : layout_core.Atom)
    (hbounds : Bounds pieces.val limits.val) :
    falsified pieces limits atom ⦃ r =>
      r = true → ∀ l, Candidate pieces.val l → ¬ (specAtom atom).holds l ⦄ := by
  unfold falsified
  have neg_not_holds : ∀ (l : Layout) (a' : layout_core.Atom),
      a'.guard = atom.guard → a'.token = atom.token → a'.anchor = atom.anchor →
      a'.after_break = atom.after_break → a'.expect = !atom.expect →
      (specAtom atom).concerns l = true →
      (specAtom a').holds l →
      ¬ (specAtom atom).holds l := by
    intro l a' hg ht ha hab he hc hn hh
    have h1 := hh hc
    have hc' : (specAtom a').concerns l = true := by
      simpa [specAtom, Atom.concerns, ha, hab] using hc
    have h2 := hn hc'
    have hev : (specAtom a').eval l = (specAtom atom).eval l := by
      cases a'; cases atom
      simp only at hg ht ha
      subst hg ht ha
      rfl
    rw [hev, h1] at h2
    simp only [specAtom, he] at h2
    cases atom.expect <;> simp at h2
  have hdec : decide (¬ atom.expect = true) = !atom.expect := by cases atom.expect <;> rfl
  cases hab : atom.after_break
  · step*
    exact neg_not_holds l
      { guard := atom.guard, token := atom.token, anchor := atom.anchor,
        expect := decide (¬ atom.expect = true), after_break := false }
      rfl rfl rfl hab.symm hdec
      (by simp [specAtom, Atom.concerns, hab]) (r_post r_post1 l r_post2)
  · cases hanc : atom.anchor with
    | none =>
      step*
      exact neg_not_holds l
        { guard := atom.guard, token := atom.token, anchor := none,
          expect := decide (¬ atom.expect = true), after_break := true }
        rfl rfl hanc.symm hab.symm hdec
        (by simp [specAtom, Atom.concerns, hanc]) (r_post r_post1 l r_post2)
    | some anchor =>
      step*
      have hlt : anchor.val < pieces.val.length := by scalar_tac
      have hopt : Opt p (l.gap anchor.val) := by
        have hp : pieces.val[anchor.val] = p := by simpa using p_post.symm
        simpa [hp] using (r_post2 anchor.val hlt).2
      have hne := b_post ‹b = true› (l.gap anchor.val) hopt
      have hmem : true ∈ l.gap anchor.val := (tailOf_ne_none_iff _).mp hne
      have hc : (specAtom atom).concerns l = true := by
        simp [specAtom, Atom.concerns, hab, hanc, hmem]
      exact neg_not_holds l
        { guard := atom.guard, token := atom.token, anchor := some anchor,
          expect := decide (¬ atom.expect = true), after_break := true }
        rfl rfl hanc.symm hab.symm hdec hc (r_post r_post1 l r_post2)

@[step]
theorem refuted_loop_spec (pieces : Slice Piece) (limits : Slice Columns)
    (atoms : Slice layout_core.Atom) (all : Bool) (i : Usize)
    (hbounds : Bounds pieces.val limits.val) :
    refuted_loop pieces limits atoms all i ⦃ r =>
      r = true → all = true ∧ ∀ k (hk : k < atoms.val.length), i.val ≤ k →
        ∀ l, Candidate pieces.val l → ¬ (specAtom atoms.val[k]).holds l ⦄ := by
  unfold refuted_loop
  step*
termination_by atoms.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem refuted_spec (pieces : Slice Piece) (limits : Slice Columns)
    (atoms : Slice layout_core.Atom) (hbounds : Bounds pieces.val limits.val) :
    refuted pieces limits atoms ⦃ r =>
      r = true → ∀ atom ∈ atoms.val, ∀ l, Candidate pieces.val l →
        ¬ (specAtom atom).holds l ⦄ := by
  unfold refuted
  step*
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem r_post2
  exact r_post r_post1 k hk (Nat.zero_le _) l r_post3

/-- Every candidate layout of `pieces` has a strictly larger line-feed bit
    vector than `winner_lf`. -/
def BreaksWorse (winner_lf : List Bool) (pieces : List Piece) : Prop :=
  winner_lf.length = pieces.length ∧
    ∃ m, ∃ (hm : m < pieces.length), ∃ (hmw : m < winner_lf.length),
      (∀ j (hj : j < m) (hjw : j < winner_lf.length) (hjp : j < pieces.length),
        winner_lf[j] = true → ∀ s, Opt pieces[j] s → true ∈ s) ∧
      winner_lf[m] = false ∧
      ∀ s, Opt pieces[m] s → true ∈ s

@[step]
theorem breaks_strictly_worse_loop_spec (winner_lf : Slice Bool) (pieces : Slice Piece)
    (prefix_ok found : Bool) (i : Usize)
    (hlen : winner_lf.val.length = pieces.val.length) (hi : i.val ≤ pieces.val.length)
    (hpre : prefix_ok = true → ∀ j (hj : j < i.val) (hjw : j < winner_lf.val.length)
      (hjp : j < pieces.val.length),
      winner_lf.val[j] = true → ∀ s, Opt pieces.val[j] s → true ∈ s) :
    breaks_strictly_worse_loop winner_lf pieces prefix_ok found i ⦃ r =>
      r = true → found = true ∨ (prefix_ok = true ∧ BreaksWorse winner_lf.val pieces.val) ⦄ := by
  unfold breaks_strictly_worse_loop
  dsimp only
  split
  · cases prefix_ok
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step*
    · simp only [↓reduceIte]
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨ p, p_post ⟩
        step as ⟨ always, always_post ⟩
        step as ⟨ b, b_post ⟩
        cases hb : b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases ha : always
          · simp only [Bool.false_eq_true, ↓reduceIte]
            step*
          · simp only [↓reduceIte]
            step*
            right
            refine ⟨hlen, i.val, by scalar_tac, by scalar_tac,
              fun j hj hjw hjp hw s hs => hpre rfl j hj hjw hjp hw s hs, ?_, ?_⟩
            · simpa [hb] using b_post.symm
            · intro s hs
              have hp : pieces.val[i.val]'(by scalar_tac) = p := by simpa using p_post.symm
              rw [hp] at hs
              exact (tailOf_ne_none_iff s).mp (always_post ha s hs)
        · simp only [↓reduceIte]
          cases ha : always
          · simp only [Bool.false_eq_true, ↓reduceIte]
            step*
          · simp only [↓reduceIte]
            step*
            intro _ j hj hjw hjp hw s hs
            by_cases hji : j < i.val
            · exact hpre rfl j hji hjw hjp hw s hs
            · have hje : j = i.val := by omega
              subst j
              have hp : pieces.val[i.val]'(by scalar_tac) = p := by simpa using p_post.symm
              rw [hp] at hs
              exact (tailOf_ne_none_iff s).mp (always_post ha s hs)
      · simp only [↓reduceIte]
        step*
  · step*
termination_by pieces.val.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem breaks_strictly_worse_spec (winner_lf : Slice Bool) (pieces : Slice Piece) :
    breaks_strictly_worse winner_lf pieces ⦃ r =>
      r = true → BreaksWorse winner_lf.val pieces.val ⦄ := by
  unfold breaks_strictly_worse
  step*

def WinnerLfPrefix (repaired : List Piece) (bits : List Bool) (out : List Bool) (n : Nat) : Prop :=
  out.length = n ∧
    ∀ j (hj : j < n) (hr : j < repaired.length) (hb : j < bits.length) (ho : j < out.length),
      out[j] =
        if bits[j] then
          match repaired[j].broken with
          | some b => (lfs b.val).contains true
          | none => false
        else (lfs repaired[j].flat.val).contains true

theorem winnerLfPrefix_push (repaired : List Piece) (bits out : List Bool) (i : Nat) (bit : Bool)
    (hpre : WinnerLfPrefix repaired bits out i)
    (hi : i < repaired.length) (hib : i < bits.length)
    (hbit : bit =
      if bits[i] then
        match repaired[i].broken with
        | some b => (lfs b.val).contains true
        | none => false
      else (lfs repaired[i].flat.val).contains true) :
    WinnerLfPrefix repaired bits (out ++ [bit]) (i + 1) := by
  have hlen : out.length = i := hpre.1
  refine ⟨by simp [hlen], fun j hj hr hb ho => ?_⟩
  by_cases hji : j < i
  · have hget : (out ++ [bit])[j] = out[j]'(by omega) := List.getElem_append_left (by omega)
    simpa [hget] using hpre.2 j hji hr hb (by omega)
  · have hje : j = i := by omega
    subst j
    have hget : (out ++ [bit])[i] = bit := by simp [hlen]
    simpa [hget] using hbit

@[step]
theorem winner_linefeeds_loop_spec (repaired : Slice Piece) (winner_bits : Slice Bool)
    (out : Vec Bool) (i : Usize)
    (hlen : winner_bits.val.length = repaired.val.length) (hi : i.val ≤ repaired.val.length)
    (hpre : WinnerLfPrefix repaired.val winner_bits.val out.val i.val)
    (hcap : out.val.length + (repaired.val.length - i.val) ≤ Usize.max) :
    winner_linefeeds_loop repaired winner_bits out i ⦃ r =>
      WinnerLfPrefix repaired.val winner_bits.val r.val repaired.val.length ⦄ := by
  unfold winner_linefeeds_loop
  dsimp only
  split
  · have hlt2 : i < winner_bits.len := by scalar_tac
    simp only [hlt2, ↓reduceIte]
    step as ⟨ b, b_post ⟩
    cases hb : b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨ p, p_post ⟩
      step as ⟨ o, o_post ⟩
      step as ⟨ out1, out1_post ⟩
      step as ⟨ i3, i3_post ⟩
      step*
      · rw [out1_post, i3_post]
        apply winnerLfPrefix_push repaired.val winner_bits.val out.val i.val _ hpre
          (by scalar_tac) (by scalar_tac)
        have hp : repaired.val[i.val]'(by scalar_tac) = p := by simpa using p_post.symm
        have hbv : winner_bits.val[i.val]'(by scalar_tac) = false := by simpa [hb] using b_post.symm
        rw [hbv, hp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [deref_val] at o_post
        have his : o.isSome = decide (tailOf (lfs p.flat.val) ≠ none) := by
          cases ho : o <;> simp [← o_post, ho]
        rw [Bool.eq_iff_iff, his, decide_eq_true_iff, tailOf_ne_none_iff, List.contains_iff_mem]
      · have hlt : i.val < repaired.val.length := by scalar_tac
        simp [out1_post, i3_post]; omega
    · simp only [↓reduceIte]
      step as ⟨ p, p_post ⟩
      step as ⟨ o, o_post, o_post1 ⟩
      step as ⟨ out1, out1_post ⟩
      step as ⟨ i3, i3_post ⟩
      step*
      · rw [out1_post, i3_post]
        apply winnerLfPrefix_push repaired.val winner_bits.val out.val i.val _ hpre
          (by scalar_tac) (by scalar_tac)
        have hp : repaired.val[i.val]'(by scalar_tac) = p := by simpa using p_post.symm
        have hbv : winner_bits.val[i.val]'(by scalar_tac) = true := by simpa [hb] using b_post.symm
        rw [hbv, hp]
        simp only [↓reduceIte]
        cases hbrk : p.broken with
        | none =>
            have ho := o_post hbrk
            simp [ho]
        | some brk =>
            have ho := o_post1 brk hbrk
            have his : o.isSome = decide (tailOf (lfs brk.val) ≠ none) := by
              cases hopt : o <;> simp [← ho, hopt]
            rw [Bool.eq_iff_iff, his, decide_eq_true_iff, tailOf_ne_none_iff, List.contains_iff_mem]
      · have hlt : i.val < repaired.val.length := by scalar_tac
        simp [out1_post, i3_post]; omega
  · step*
termination_by repaired.val.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem winner_linefeeds_spec (repaired : Slice Piece) (winner_bits : Slice Bool)
    (hlen : winner_bits.val.length = repaired.val.length) :
    winner_linefeeds repaired winner_bits ⦃ r =>
      WinnerLfPrefix repaired.val winner_bits.val r.val repaired.val.length ⦄ := by
  unfold winner_linefeeds
  step*
  refine ⟨by simp, fun j hj => by scalar_tac⟩

/-! ## Row refinement, breakCode comparison, and cover-tree soundness -/

/-- `sub` refines `orig`: same length, same item texts, and every separator
    allowed by `sub` is allowed by `orig`. -/
def SubRows (sub orig : List Row) : Prop :=
  List.Forall₂ (fun r' r => (∀ g ∈ r'.1, g ∈ r.1) ∧ r'.2 = r.2) sub orig

theorem subRows_refl (rows : List Row) : SubRows rows rows := by
  induction rows with
  | nil => exact .nil
  | cons r rs ih => exact .cons ⟨fun _ h => h, rfl⟩ ih

theorem subRows_trans {a b c : List Row} (h1 : SubRows a b) (h2 : SubRows b c) :
    SubRows a c := by
  induction h1 generalizing c with
  | nil => cases h2; exact .nil
  | cons head _ ih =>
      cases h2 with
      | cons head2 tail2 =>
          exact .cons ⟨fun g hg => head2.1 g (head.1 g hg), head.2.trans head2.2⟩ (ih tail2)

theorem subRows_choices {sub orig : List Row} (h : SubRows sub orig) {gaps : List String}
    (hc : Choices sub gaps) : Choices orig gaps := by
  induction h generalizing gaps with
  | nil => cases hc; exact .nil
  | cons head _ ih =>
      cases hc with
      | cons hg htail => exact .cons (head.1 _ hg) (ih htail)

theorem subRows_texts {sub orig : List Row} (h : SubRows sub orig) :
    sub.map Prod.snd = orig.map Prod.snd := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp [head.2, ih]

theorem subRows_length {sub orig : List Row} (h : SubRows sub orig) :
    sub.length = orig.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem encoding_length' {pieces : List Piece} {rows : List Row} (h : Encoding pieces rows) :
    pieces.length = rows.length := by
  induction h <;> simp_all

theorem refines_encoding {orig rep : List Piece} {rows : List Row}
    (h : Encoding orig rows) (hlen : orig.length = rep.length)
    (href : ∀ j (hj : j < orig.length) (hjr : j < rep.length), PieceRefines orig[j] rep[j]) :
    ∃ repRows, Encoding rep repRows ∧ SubRows repRows rows ∧
      (BreakLaw rows → BreakLaw repRows) := by
  induction h generalizing rep with
  | nil =>
      cases rep with
      | nil => exact ⟨[], .nil, .nil, fun _ => fun _ hm => by simp at hm⟩
      | cons _ _ => simp at hlen
  | fixed p flat item ps rs hf hb ht rest ih =>
      cases rep with
      | nil => simp at hlen
      | cons r rs' =>
          have h0 := href 0 (by simp) (by simp)
          have hrest : ∀ j (hj : j < ps.length) (hjr : j < rs'.length),
              PieceRefines ps[j] rs'[j] := fun j hj hjr =>
            href (j + 1) (by simpa using hj) (by simpa using hjr)
          obtain ⟨tailRows, htailEnc, htailSub, htailLaw⟩ :=
            ih (by simpa using hlen) hrest
          have hlaw' : BreakLaw (([flat], item) :: rs) → BreakLaw (([flat], item) :: tailRows) := by
            intro hlaw row hrow f b he
            rcases List.mem_cons.mp hrow with rfl | hmem
            · simp at he
            · exact htailLaw (fun r' hr' => hlaw r' (List.mem_cons_of_mem _ hr')) row hmem f b he
          rcases h0 with ⟨hff, hii, hbb⟩ | ⟨_, _, ob, hob, _⟩
          · rcases hbb with ⟨_, hrb⟩ | ⟨_, _, hob, _, _⟩
            · exact ⟨([flat], item) :: tailRows,
                .fixed r flat item rs' tailRows (hff.symm.trans hf) hrb (hii.symm.trans ht) htailEnc,
                .cons ⟨fun _ hg => hg, rfl⟩ htailSub, hlaw'⟩
            · simp [hb] at hob
          · simp [hb] at hob
  | flexible p flat broken item ob ps rs hf hb hbreak ht rest ih =>
      cases rep with
      | nil => simp at hlen
      | cons r rs' =>
          have h0 := href 0 (by simp) (by simp)
          have hrest : ∀ j (hj : j < ps.length) (hjr : j < rs'.length),
              PieceRefines ps[j] rs'[j] := fun j hj hjr =>
            href (j + 1) (by simpa using hj) (by simpa using hjr)
          obtain ⟨tailRows, htailEnc, htailSub, htailLaw⟩ :=
            ih (by simpa using hlen) hrest
          rcases h0 with ⟨hff, hii, hbb⟩ | ⟨hii, hrb, ob', hob', hchoice⟩
          · rcases hbb with ⟨hpnone, _⟩ | ⟨oa, rb, hoa, hrb, heq⟩
            · simp [hb] at hpnone
            · have hob_eq : oa = ob := by
                have := hb.symm.trans hoa
                simpa using this.symm
              subst hob_eq
              refine ⟨([flat, broken], item) :: tailRows,
                .flexible r flat broken item rb rs' tailRows
                  (hff.symm.trans hf) hrb (heq.symm.trans hbreak) (hii.symm.trans ht) htailEnc,
                .cons ⟨fun _ hg => hg, rfl⟩ htailSub, ?_⟩
              intro hlaw row hrow f b he
              rcases List.mem_cons.mp hrow with rfl | hmem
              · exact hlaw _ (List.mem_cons_self ..) f b he
              · exact htailLaw (fun r' hr' => hlaw r' (List.mem_cons_of_mem _ hr')) row hmem f b he
          · have hob_eq : ob' = ob := by
              have := hb.symm.trans hob'
              simpa using this.symm
            subst hob_eq
            rcases hchoice with hflat | hbrk
            · refine ⟨([flat], item) :: tailRows,
                .fixed r flat item rs' tailRows (hflat.trans hf) hrb (hii.symm.trans ht) htailEnc,
                .cons ⟨fun g hg => by simp_all, rfl⟩ htailSub, ?_⟩
              intro hlaw row hrow f b he
              rcases List.mem_cons.mp hrow with rfl | hmem
              · simp at he
              · exact htailLaw (fun r' hr' => hlaw r' (List.mem_cons_of_mem _ hr')) row hmem f b he
            · refine ⟨([broken], item) :: tailRows,
                .fixed r broken item rs' tailRows (hbrk.trans hbreak) hrb (hii.symm.trans ht) htailEnc,
                .cons ⟨fun g hg => by simp_all, rfl⟩ htailSub, ?_⟩
              intro hlaw row hrow f b he
              rcases List.mem_cons.mp hrow with rfl | hmem
              · simp at he
              · exact htailLaw (fun r' hr' => hlaw r' (List.mem_cons_of_mem _ hr')) row hmem f b he

theorem eq_pieces_choices {a b : List Piece} {rowsA rowsB : List Row}
    (hA : Encoding a rowsA) (hB : Encoding b rowsB)
    (hlen : a.length = b.length)
    (heq : ∀ j (hj : j < a.length) (hjb : j < b.length), PieceEq a[j] b[j])
    {gaps : List String} :
    Choices rowsA gaps → Choices rowsB gaps := by
  induction hA generalizing b rowsB gaps with
  | nil =>
      cases hB with
      | nil => exact id
      | _ => simp at hlen
  | fixed p flat item ps rs hf hb ht rest ih =>
      cases hB with
      | nil => simp at hlen
      | fixed r flat' item' rs' rowsB' hf' hb' ht' rest' =>
          intro hc
          cases hc with
          | cons hg htail =>
              have h0 := heq 0 (by simp) (by simp)
              have hfeq : flat = flat' := encode_injective (hf.symm.trans (h0.1.trans hf'))
              subst hfeq
              exact .cons hg (ih rest' (by simpa using hlen)
                (fun j hj hjb => heq (j + 1) (by simpa using hj) (by simpa using hjb)) htail)
      | flexible r _ _ _ _ _ _ _ hb' _ _ _ =>
          exfalso
          have h0 := heq 0 (by simp) (by simp)
          rcases h0.2.2 with ⟨_, hnone⟩ | ⟨_, _, hsome, _, _⟩
          · simp [hb'] at hnone
          · simp [hb] at hsome
  | flexible p flat broken item ob ps rs hf hb hbreak ht rest ih =>
      cases hB with
      | nil => simp at hlen
      | fixed r _ _ _ _ _ hb' _ _ =>
          exfalso
          have h0 := heq 0 (by simp) (by simp)
          rcases h0.2.2 with ⟨hnone, _⟩ | ⟨_, _, _, hsome, _⟩
          · simp [hb] at hnone
          · simp [hb'] at hsome
      | flexible r flat' broken' item' ob' rs' rowsB' hf' hb' hbreak' ht' rest' =>
          intro hc
          cases hc with
          | cons hg htail =>
              have h0 := heq 0 (by simp) (by simp)
              have hfeq : flat = flat' := encode_injective (hf.symm.trans (h0.1.trans hf'))
              have hbeq : broken = broken' := by
                rcases h0.2.2 with ⟨hnone, _⟩ | ⟨oa, oa', hoa, hoa', hoaeq⟩
                · simp [hb] at hnone
                · have h1 : oa = ob := by simpa using (hb.symm.trans hoa).symm
                  have h2 : oa' = ob' := by simpa using (hb'.symm.trans hoa').symm
                  subst h1; subst h2
                  exact encode_injective (hbreak.symm.trans (hoaeq.trans hbreak'))
              subst hfeq; subst hbeq
              exact .cons hg (ih rest' (by simpa using hlen)
                (fun j hj hjb => heq (j + 1) (by simpa using hj) (by simpa using hjb)) htail)

theorem fixedAt_split {pieces flatBox brokenBox : List Piece} {rows : List Row}
    (hEnc : Encoding pieces rows) (k : Nat) (hk : k < pieces.length) (bk : Vec U32)
    (hbk : pieces[k].broken = some bk)
    (hFlat : FixedAt pieces k false flatBox)
    (hBroken : FixedAt pieces k true brokenBox) :
    ∃ flatRows brokenRows,
      Encoding flatBox flatRows ∧ SubRows flatRows rows ∧
      Encoding brokenBox brokenRows ∧ SubRows brokenRows rows ∧
      (∀ gaps, Choices rows gaps → Choices flatRows gaps ∨ Choices brokenRows gaps) := by
  induction hEnc generalizing k flatBox brokenBox with
  | nil => simp at hk
  | fixed p flat item ps rs hf hb ht rest ih =>
      cases k with
      | zero =>
          simp [hb] at hbk
      | succ k' =>
          cases flatBox with
          | nil => simp [FixedAt] at hFlat
          | cons f0 fs =>
              cases brokenBox with
              | nil => simp [FixedAt] at hBroken
              | cons b0 bs =>
                  have hf0 : PieceEq p f0 := by
                    have h := hFlat.2 0 (by simp) (by simp)
                    simpa [List.getElem_cons_zero] using h
                  have hb0 : PieceEq p b0 := by
                    have h := hBroken.2 0 (by simp) (by simp)
                    simpa [List.getElem_cons_zero] using h
                  have hFtail : FixedAt ps k' false fs := by
                    refine ⟨by simpa using hFlat.1, fun j hj hjo => ?_⟩
                    have h := hFlat.2 (j + 1) (by simpa using hj) (by simpa using hjo)
                    simpa [List.getElem_cons_succ] using h
                  have hBtail : FixedAt ps k' true bs := by
                    refine ⟨by simpa using hBroken.1, fun j hj hjo => ?_⟩
                    have h := hBroken.2 (j + 1) (by simpa using hj) (by simpa using hjo)
                    simpa [List.getElem_cons_succ] using h
                  obtain ⟨fRows, bRows, hfEnc, hfSub, hbEnc, hbSub, hsplit⟩ :=
                    ih k' (by simpa using hk) (by simpa using hbk) hFtail hBtail
                  have hf0none : f0.broken = none := by
                    rcases hf0.2.2 with ⟨_, h2⟩ | ⟨_, _, h1, _, _⟩
                    · exact h2
                    · simp [hb] at h1
                  have hb0none : b0.broken = none := by
                    rcases hb0.2.2 with ⟨_, h2⟩ | ⟨_, _, h1, _, _⟩
                    · exact h2
                    · simp [hb] at h1
                  refine ⟨([flat], item) :: fRows, ([flat], item) :: bRows,
                    .fixed f0 flat item fs fRows (hf0.1.symm.trans hf) hf0none
                      (hf0.2.1.symm.trans ht) hfEnc,
                    .cons ⟨fun _ hg => hg, rfl⟩ hfSub,
                    .fixed b0 flat item bs bRows (hb0.1.symm.trans hf) hb0none
                      (hb0.2.1.symm.trans ht) hbEnc,
                    .cons ⟨fun _ hg => hg, rfl⟩ hbSub, ?_⟩
                  intro gaps hch
                  cases hch with
                  | cons hg htail =>
                      rcases hsplit _ htail with hf' | hb'
                      · exact .inl (.cons hg hf')
                      · exact .inr (.cons hg hb')
  | flexible p flat broken item ob ps rs hf hb hbreak ht rest ih =>
      cases flatBox with
      | nil => simp [FixedAt] at hFlat
      | cons f0 fs =>
          cases brokenBox with
          | nil => simp [FixedAt] at hBroken
          | cons b0 bs =>
              cases k with
              | zero =>
                  have hf0 := hFlat.2 0 (by simp) (by simp)
                  have hb0 := hBroken.2 0 (by simp) (by simp)
                  simp only [List.getElem_cons_zero, ↓reduceIte, forall_true_left,
                    Bool.false_eq_true, false_implies, and_true] at hf0 hb0
                  have hfs : ∀ j (hj : j < ps.length) (hjo : j < fs.length),
                      PieceRefines ps[j] fs[j] := fun j hj hjo => by
                    have h := hFlat.2 (j + 1) (by simpa using hj) (by simpa using hjo)
                    simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte] at h
                    exact .inl h
                  have hbs : ∀ j (hj : j < ps.length) (hjo : j < bs.length),
                      PieceRefines ps[j] bs[j] := fun j hj hjo => by
                    have h := hBroken.2 (j + 1) (by simpa using hj) (by simpa using hjo)
                    simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte] at h
                    exact .inl h
                  obtain ⟨fRows, hfEnc, hfSub, _⟩ :=
                    refines_encoding rest (by simpa using hFlat.1.symm) hfs
                  obtain ⟨bRows, hbEnc, hbSub, _⟩ :=
                    refines_encoding rest (by simpa using hBroken.1.symm) hbs
                  have hftail : ∀ gaps, Choices rs gaps → Choices fRows gaps := fun gaps =>
                    eq_pieces_choices rest hfEnc (by simpa using hFlat.1.symm)
                      (fun j hj hjo => by
                        have h := hFlat.2 (j + 1) (by simpa using hj) (by simpa using hjo)
                        simpa [List.getElem_cons_succ] using h)
                  have hbtail : ∀ gaps, Choices rs gaps → Choices bRows gaps := fun gaps =>
                    eq_pieces_choices rest hbEnc (by simpa using hBroken.1.symm)
                      (fun j hj hjo => by
                        have h := hBroken.2 (j + 1) (by simpa using hj) (by simpa using hjo)
                        simpa [List.getElem_cons_succ] using h)
                  refine ⟨([flat], item) :: fRows, ([broken], item) :: bRows,
                    .fixed f0 flat item fs fRows (hf0.2.2.trans hf) hf0.2.1 (hf0.1.trans ht) hfEnc,
                    .cons ⟨fun g hg => by simp_all, rfl⟩ hfSub,
                    .fixed b0 broken item bs bRows ((hb0.2.2.2 ob hb).trans hbreak) hb0.2.1
                      (hb0.1.trans ht) hbEnc,
                    .cons ⟨fun g hg => by simp_all, rfl⟩ hbSub, ?_⟩
                  intro gaps hch
                  cases hch with
                  | cons hg htail =>
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with rfl | rfl
                      · exact .inl (.cons (by simp) (hftail _ htail))
                      · exact .inr (.cons (by simp) (hbtail _ htail))
              | succ k' =>
                  have hf0 : PieceEq p f0 := by
                    have h := hFlat.2 0 (by simp) (by simp)
                    simpa [List.getElem_cons_zero] using h
                  have hb0 : PieceEq p b0 := by
                    have h := hBroken.2 0 (by simp) (by simp)
                    simpa [List.getElem_cons_zero] using h
                  have hFtail : FixedAt ps k' false fs := by
                    refine ⟨by simpa using hFlat.1, fun j hj hjo => ?_⟩
                    have h := hFlat.2 (j + 1) (by simpa using hj) (by simpa using hjo)
                    simpa [List.getElem_cons_succ] using h
                  have hBtail : FixedAt ps k' true bs := by
                    refine ⟨by simpa using hBroken.1, fun j hj hjo => ?_⟩
                    have h := hBroken.2 (j + 1) (by simpa using hj) (by simpa using hjo)
                    simpa [List.getElem_cons_succ] using h
                  obtain ⟨fRows, bRows, hfEnc, hfSub, hbEnc, hbSub, hsplit⟩ :=
                    ih k' (by simpa using hk) (by simpa using hbk) hFtail hBtail
                  rcases hf0.2.2 with ⟨hnone, _⟩ | ⟨oa1, fa, hoa1, hfa, heq1⟩
                  · simp [hb] at hnone
                  rcases hb0.2.2 with ⟨hnone, _⟩ | ⟨oa2, ba, hoa2, hba, heq2⟩
                  · simp [hb] at hnone
                  have ho1 : oa1 = ob := by simpa using (hb.symm.trans hoa1).symm
                  have ho2 : oa2 = ob := by simpa using (hb.symm.trans hoa2).symm
                  subst ho1; subst ho2
                  refine ⟨([flat, broken], item) :: fRows, ([flat, broken], item) :: bRows,
                    .flexible f0 flat broken item fa fs fRows
                      (hf0.1.symm.trans hf) hfa (heq1.symm.trans hbreak) (hf0.2.1.symm.trans ht) hfEnc,
                    .cons ⟨fun _ hg => hg, rfl⟩ hfSub,
                    .flexible b0 flat broken item ba bs bRows
                      (hb0.1.symm.trans hf) hba (heq2.symm.trans hbreak) (hb0.2.1.symm.trans ht) hbEnc,
                    .cons ⟨fun _ hg => hg, rfl⟩ hbSub, ?_⟩
                  intro gaps hch
                  cases hch with
                  | cons hg htail =>
                      rcases hsplit _ htail with hf' | hb'
                      · exact .inl (.cons hg hf')
                      · exact .inr (.cons hg hb')

theorem bitsCode_bound (gaps : List String) : bitsCode gaps < 2 ^ gaps.length := by
  induction gaps with
  | nil => simp [bitsCode]
  | cons g gs ih =>
      simp only [bitsCode, List.length_cons, pow_succ]
      split <;> omega

theorem bitsCode_lt_of_prefix (a b : List String) (m : Nat)
    (hlen : a.length = b.length) (hm : m < a.length)
    (hpre : ∀ j (hj : j < m), (a[j]'(by omega)).contains '\n' = true →
      (b[j]'(by omega)).contains '\n' = true)
    (ha : (a[m]'hm).contains '\n' = false)
    (hb : (b[m]'(by omega)).contains '\n' = true) :
    bitsCode a < bitsCode b := by
  induction a generalizing b m with
  | nil => simp at hm
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          have htl : xs.length = ys.length := by simpa using hlen
          cases m with
          | zero =>
              simp only [List.getElem_cons_zero] at ha hb
              simp only [bitsCode, ha, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              have hbd := bitsCode_bound xs
              rw [htl] at hbd
              omega
          | succ m' =>
              have h0 := hpre 0 (Nat.zero_lt_succ _)
              simp only [List.getElem_cons_zero] at h0
              have hih := ih ys m' htl (by simpa using hm)
                (fun j hj => hpre (j + 1) (Nat.succ_lt_succ hj))
                (by simpa using ha) (by simpa using hb)
              simp only [bitsCode, htl]
              cases hx : x.contains '\n' <;> cases hy : y.contains '\n'
              · simp; omega
              · have hbd := bitsCode_bound xs
                rw [htl] at hbd
                simp; omega
              · exfalso
                have := h0 hx
                simp [hy] at this
              · simp; omega

theorem feeds_contains_true_iff (s : String) : (true ∈ feeds s) ↔ s.contains '\n' = true := by
  rw [String.contains_char_eq]
  simp [feeds]

theorem lfs_encode_eq (s : String) : lfs (encode s) = feeds s := by
  simp only [lfs, encode, feeds, List.map_map]
  apply List.map_congr_left
  intro c _
  simp [Function.comp_apply]

theorem lfs_encode_contains (s : String) :
    (lfs (encode s)).contains true = s.contains '\n' := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, lfs_encode_eq, feeds_contains_true_iff]

theorem bitsCode_lt_of_breaksWorse (winnerGaps otherGaps : List String)
    (winner_lf : List Bool) (pieces : List Piece) (items : List Item)
    (hwlen : winnerGaps.length = pieces.length)
    (holen : otherGaps.length = pieces.length)
    (hwlf : ∀ j (hj : j < pieces.length) (hjw : j < winner_lf.length),
      winner_lf[j] = (winnerGaps[j]'(by omega)).contains '\n')
    (hbw : BreaksWorse winner_lf pieces)
    (hcand : Candidate pieces (layout otherGaps items)) :
    bitsCode winnerGaps < bitsCode otherGaps := by
  obtain ⟨hwl, m, hm, hmw, hpre, hwm, hpm⟩ := hbw
  apply bitsCode_lt_of_prefix winnerGaps otherGaps m (by omega) (by omega)
  · intro j hj hwj
    have hjw : j < winner_lf.length := by omega
    have hw_eq := hwlf j (by omega) hjw
    have hwtrue : winner_lf[j] = true := by rw [hw_eq, hwj]
    have hopt := (hcand j (by omega)).2
    have hmem : true ∈ (layout otherGaps items).gap j := hpre j hj hjw (by omega) hwtrue _ hopt
    have hget : otherGaps.getD j "" = otherGaps[j]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < otherGaps.length)]
    simp only [layout, hget] at hmem
    exact (feeds_contains_true_iff _).mp hmem
  · rw [← hwlf m hm hmw, hwm]
  · have hopt := (hcand m hm).2
    have hmem : true ∈ (layout otherGaps items).gap m := hpm _ hopt
    have hget : otherGaps.getD m "" = otherGaps[m]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m < otherGaps.length)]
    simp only [layout, hget] at hmem
    exact (feeds_contains_true_iff _).mp hmem

theorem trace_bits_length (pieces : List Piece) (rows : List (Vec Score)) (col : Nat) :
    (Ranked.trace pieces rows col).2.length = pieces.length := by
  induction pieces generalizing rows col with
  | nil => simp [Ranked.trace]
  | cons _ _ ih => simp [Ranked.trace, ih]

theorem winner_bits_trace (pieces : List Piece) (rows : List (Vec Score)) (subRows : List Row)
    (hEnc : Encoding pieces subRows) (col : Nat)
    (j : Nat) (hj : j < pieces.length) :
    let bits := (Ranked.trace pieces rows col).2
    bits.length = pieces.length ∧
      ∀ (hb : j < bits.length),
        (if bits[j] then
          match pieces[j].broken with
          | some b => (lfs b.val).contains true
          | none => false
        else (lfs pieces[j].flat.val).contains true) =
        ((gapsAt pieces subRows (Ranked.optIndex pieces rows col))[j]'(by
          rw [gapsAt_length hEnc]; exact hj)).contains '\n' := by
  induction hEnc generalizing rows col j with
  | nil => simp at hj
  | fixed p flat item ps rs hf hb ht rest ih =>
      have hpol : Ranked.policy p col (Ranked.rowAt rows 1) = false := by
        have ha := Ranked.policy_allowed p col (Ranked.rowAt rows 1)
        cases hp : Ranked.policy p col (Ranked.rowAt rows 1)
        · rfl
        · simp [Ranked.allowed, hb] at ha
          exact absurd hp (by simp [ha])
      cases j with
      | zero =>
          have hlen := trace_bits_length ps rows.tail (Ranked.state p false col).1
          refine ⟨by simp [Ranked.trace, hpol, hlen], fun _ => ?_⟩
          simp only [Ranked.trace, hpol, List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte,
            gapsAt, hf]
          exact lfs_encode_contains flat
      | succ j' =>
          have hih := ih rows.tail (Ranked.state p false col).1 j' (by simpa using hj)
          refine ⟨by simp [Ranked.trace, hpol, hih.1], fun hb' => ?_⟩
          simpa [Ranked.trace, hpol, gapsAt, Ranked.optIndex, Ranked.branchIndex, hb] using
            hih.2 (by simpa [Ranked.trace, hpol] using hb')
  | flexible p flat broken item ob ps rs hf hb hbreak ht rest ih =>
      cases j with
      | zero =>
          have hlen : ∀ (c : Nat), (Ranked.trace ps rows.tail c).2.length = ps.length :=
            fun c => trace_bits_length ps rows.tail c
          refine ⟨by simp [Ranked.trace, hlen], fun _ => ?_⟩
          cases hpol : Ranked.policy p col (Ranked.rowAt rows 1)
          · have hlt := Ranked.optIndex_bound ps rows.tail (Ranked.state p false col).1
            simp only [Ranked.trace, hpol, List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte,
              gapsAt, Ranked.optIndex, Ranked.branchIndex, hlt, hf]
            exact lfs_encode_contains flat
          · have hlt := Ranked.optIndex_bound ps rows.tail (Ranked.state p true col).1
            have hge : ¬ (ways ps + Ranked.optIndex ps rows.tail (Ranked.state p true col).1 < ways ps) := by
              omega
            simp only [Ranked.trace, hpol, List.getElem_cons_zero, ↓reduceIte,
              gapsAt, Ranked.optIndex, Ranked.branchIndex, hb, hge, hbreak]
            exact lfs_encode_contains broken
      | succ j' =>
          cases hpol : Ranked.policy p col (Ranked.rowAt rows 1)
          · have hih := ih rows.tail (Ranked.state p false col).1 j' (by simpa using hj)
            have hlt := Ranked.optIndex_bound ps rows.tail (Ranked.state p false col).1
            refine ⟨by simp [Ranked.trace, hpol, hih.1], fun hb' => ?_⟩
            simpa [Ranked.trace, hpol, gapsAt, Ranked.optIndex, Ranked.branchIndex, hb, hlt] using
              hih.2 (by simpa [Ranked.trace, hpol] using hb')
          · have hih := ih rows.tail (Ranked.state p true col).1 j' (by simpa using hj)
            have hge : ¬ (ways ps + Ranked.optIndex ps rows.tail (Ranked.state p true col).1 < ways ps) := by
              omega
            refine ⟨by simp [Ranked.trace, hpol, hih.1], fun hb' => ?_⟩
            simpa [Ranked.trace, hpol, gapsAt, Ranked.optIndex, Ranked.branchIndex, hb, hge,
              Nat.add_sub_cancel_left] using hih.2 (by simpa [Ranked.trace, hpol] using hb')

theorem score_less_spec' (a b : Score) :
    score_less a b ⦃ r =>
      r = true → a.overflow.val < b.overflow.val ∨
        (a.overflow.val = b.overflow.val ∧ a.linefeeds.val < b.linefeeds.val) ⦄ := by
  unfold score_less
  step*

theorem gapsAt_candidate' {pieces : List Piece} {rows : List Row} (h : Encoding pieces rows)
    (index : Nat) :
    Layout.Candidate pieces
      ⟨fun i => feeds ((gapsAt pieces rows index).getD i ""),
        fun i => feeds ((rows.map Prod.snd).getD i "")⟩ := by
  induction h generalizing index with
  | nil =>
      intro i hi
      simp at hi
  | fixed p flat item ps rows hf hb ht rest ih =>
      intro i hi
      cases i with
      | zero => simp [gapsAt, Layout.Opt, hf, ht, lfs_encode_eq]
      | succ i => simpa [gapsAt] using ih index i (by simpa using hi)
  | flexible p flat broken item b ps rows hf hb hbreak ht rest ih =>
      intro i hi
      simp only [gapsAt]
      split
      · cases i with
        | zero => simp [Layout.Opt, hf, ht, lfs_encode_eq]
        | succ i => simpa using ih index i (by simpa using hi)
      · cases i with
        | zero => simp [Layout.Opt, hb, hbreak, ht, lfs_encode_eq]
        | succ i => simpa using ih (index - ways ps) i (by simpa using hi)

theorem itemTexts_getD' (contents : Contents) (i : Nat) :
    (itemTexts contents).getD i "" = (contents.items[i]?.map (·.text)).getD "" := by
  simp only [itemTexts, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]
  split
  · simp
  · rename_i hi
    rw [List.getElem?_eq_none (by omega : contents.items.length ≤ i)]
    cases h : i - contents.items.length <;> simp

theorem vec_index_zero {α : Type} (v : Vec α) (x : α) (hlt : 0 < v.val.length)
    (h : Vec.index (core.slice.index.SliceIndexUsizeSlice α) v 0#usize = ok x) :
    x = v.val[0] := by
  have hs : Vec.index (core.slice.index.SliceIndexUsizeSlice α) v 0#usize ⦃ r => r = v.val[0] ⦄ := by
    step*
  simpa [h] using hs

/--
If `check_cover_step` returns `ok true` on a sub-box `pieces` encoding `subRows`
(a refinement of `roleRows frontend input.contents`), then NO accepted module
`other` with `other.contents = input.contents` and `Choices subRows other.gaps`
can outrank the emitted optimum `m` of `repaired`.
-/
theorem check_cover_step_sound
    (frontend : Frontend) (necessary : Contents → List Clause)
    (hnec : NecessaryContract frontend necessary)
    (input m : Module) (accepted : Accepted frontend input)
    (hm_contents : m.contents = input.contents) (hm_zero : violations frontend m = 0)
    (repaired : Slice Piece) (repRows : List Row)
    (hrepEnc : Encoding repaired.val repRows)
    (hrepSub : SubRows repRows (roleRows frontend input.contents))
    (wrows : Slice (Vec Score)) (htable : Ranked.TableGood repaired.val wrows.val)
    (hm_gaps : m.gaps = gapsAt repaired.val repRows (Ranked.optIndex repaired.val wrows.val 0))
    (winner_score : Score)
    (hws : winner_score.overflow.val = overflow m.source ∧
      winner_score.linefeeds.val = linefeeds m.source)
    (winner_lf : Slice Bool)
    (hwlf_len : winner_lf.val.length = repaired.val.length)
    (hwlf : ∀ j (hj : j < repaired.val.length) (hjw : j < winner_lf.val.length),
      winner_lf.val[j] = (m.gaps[j]'(by
        rw [hm_gaps, gapsAt_length hrepEnc]; exact hj)).contains '\n')
    (necClauses : Slice (Vec layout_core.Atom))
    (hnecRules : necessary input.contents =
      necClauses.val.map (fun clause => clause.val.map Layout.specAtom))
    (tables : Slice (Vec (Vec Score))) (steps : Slice CoverStep)
    (hm_opt_rep : ∀ other, Accepted frontend other → other.contents = input.contents →
      Choices repRows other.gaps → ¬ Better frontend other m) :
    ∀ (index : Usize) (pieces : Slice Piece) (subRows : List Row),
      Encoding pieces.val subRows →
      SubRows subRows (roleRows frontend input.contents) →
      check_cover_step pieces repaired winner_score winner_lf necClauses tables steps index = ok true →
      ∀ other, Accepted frontend other → other.contents = input.contents →
        Choices subRows other.gaps → ¬ Better frontend other m := by
  intro index
  induction hfuel : steps.val.length - index.val using Nat.strong_induction_on generalizing index with
  | ind d ih =>
      intro pieces subRows hEnc hSub hcheck other haOther hcOther hchOther
      unfold check_cover_step at hcheck
      dsimp only at hcheck
      by_cases hge : index ≥ steps.len
      · simp [hge] at hcheck
      simp only [hge, ↓reduceIte] at hcheck
      obtain ⟨step, hstep, hcheck⟩ := bind_success hcheck
      have hstep_lt : index.val < steps.val.length := by scalar_tac
      by_cases ht0 : step.tag = 0#u8
      · -- Tag 0: Kept (pieces == repaired)
        simp only [ht0, ↓reduceIte] at hcheck
        have heq : pieces.val.length = repaired.val.length ∧
            ∀ j (hj : j < pieces.val.length) (hjr : j < repaired.val.length),
              PieceEq pieces.val[j] repaired.val[j] := by
          have hs := eq_pieces_spec pieces repaired
          simpa [hcheck] using hs
        have hchRep := eq_pieces_choices hEnc hrepEnc heq.1 heq.2 hchOther
        exact hm_opt_rep other haOther hcOther hchRep
      simp only [ht0, ↓reduceIte] at hcheck
      by_cases ht1 : step.tag = 1#u8
      · -- Tag 1: Refuted by necClauses[step.arg0]
        simp only [ht1, ↓reduceIte] at hcheck
        by_cases hnge : step.arg0 ≥ necClauses.len
        · simp [hnge] at hcheck
        simp only [hnge, ↓reduceIte] at hcheck
        obtain ⟨obounds, hobounds, hcheck⟩ := bind_success hcheck
        cases obounds with
        | none => simp at hcheck
        | some limits =>
            have hbounds : Bounds pieces.val limits.val := by
              have hb := bounds_spec pieces
              simpa [hobounds] using hb
            obtain ⟨clause, hclause_idx, hcheck⟩ := bind_success hcheck
            have hcl_mem : clause ∈ necClauses.val := by
              have hlt : step.arg0.val < necClauses.val.length := by scalar_tac
              have hcl : clause = necClauses.val[step.arg0.val] := by
                have hi := Slice.index_usize_spec necClauses step.arg0 (by scalar_tac)
                simpa [hclause_idx] using hi
              rw [hcl]
              exact List.getElem_mem hlt
            have href : ∀ atom ∈ clause.val, ∀ l, Candidate pieces.val l →
                ¬ (specAtom atom).holds l := by
              have hr := refuted_spec pieces limits.deref clause.deref (by simpa [deref_val] using hbounds)
              simpa [hcheck, deref_val] using hr
            -- Show `other` is a candidate of `pieces`, contradicting NecessaryContract.
            obtain ⟨idx, _, hgi⟩ := gapsAt_complete hEnc hchOther
            have hcand : Candidate pieces.val (layout other.gaps input.contents.items) := by
              have hc' := gapsAt_candidate' hEnc idx
              have htexts : subRows.map Prod.snd = (roleRows frontend input.contents).map Prod.snd :=
                subRows_texts hSub
              have he : layout (gapsAt pieces.val subRows idx) input.contents.items =
                  ⟨fun i => feeds ((gapsAt pieces.val subRows idx).getD i ""),
                    fun i => feeds ((subRows.map Prod.snd).getD i "")⟩ := by
                simp only [layout, htexts, rows_texts, itemTexts_getD']
              rw [← hgi, he]
              exact hc'
            have hsat := hnec input other accepted haOther hcOther
            rw [hnecRules] at hsat
            obtain ⟨a, ha_mem, ha_holds⟩ := hsat (clause.val.map specAtom)
              (List.mem_map_of_mem hcl_mem)
            obtain ⟨atom, hatom_mem, rfl⟩ := List.mem_map.mp ha_mem
            exact False.elim (href atom hatom_mem _ hcand ha_holds)
      simp only [ht1, ↓reduceIte] at hcheck
      by_cases ht2 : step.tag = 2#u8
      · -- Tag 2: Dominated via ranked_core::verify
        simp only [ht2, ↓reduceIte] at hcheck
        by_cases htge : step.arg0 ≥ tables.len
        · simp [htge] at hcheck
        simp only [htge, ↓reduceIte] at hcheck
        obtain ⟨rows_b, _, hcheck⟩ := bind_success hcheck
        by_cases hr0 : rows_b.len = 0#usize
        · simp [hr0] at hcheck
        simp only [hr0, ↓reduceIte] at hcheck
        obtain ⟨row0, hrow0, hcheck⟩ := bind_success hcheck
        by_cases hr00 : row0.len = 0#usize
        · simp [hr00] at hcheck
        simp only [hr00, ↓reduceIte] at hcheck
        obtain ⟨bver, hbver, hcheck⟩ := bind_success hcheck
        cases bver with
        | false => simp at hcheck
        | true =>
            simp only [↓reduceIte] at hcheck
            have htb : Ranked.TableGood pieces.val rows_b.val := by
              have hv := Ranked.verify_spec pieces rows_b.deref
              simpa [hbver, deref_val] using hv
            obtain ⟨bound, hbound, hcheck⟩ := bind_success hcheck
            obtain ⟨r0, hr0_idx, hcheck⟩ := bind_success hcheck
            -- Extract `bound = rows_b[0][0]`.
            have hrows_ne : 0 < rows_b.val.length := by scalar_tac
            have hrow0_eq : row0 = rows_b.val[0] := vec_index_zero rows_b row0 hrows_ne hrow0
            have hrow0_ne : 0 < row0.val.length := by scalar_tac
            have hbound_eq : bound = row0.val[0] := vec_index_zero row0 bound hrow0_ne hbound
            -- Relate `bound` to `(overflow other.source, linefeeds other.source)` via optimum_index.
            obtain ⟨idx, hidx_lt, hgi⟩ := gapsAt_complete hEnc hchOther
            have hopt := Ranked.optimum_index pieces.val rows_b.val 0 htb (by omega)
            have hkey_le := hopt.2.2 idx hidx_lt
            rw [Ranked.keyAt_zero, Ranked.keyAt_zero] at hkey_le
            have hrowAt0 : Ranked.rowAt rows_b.val 0 = row0.val := by
              simp [Ranked.rowAt, hrows_ne, hrow0_eq]
            have hbound_key : (bound.overflow.val, bound.linefeeds.val) =
                key pieces.val (Ranked.optIndex pieces.val rows_b.val 0) := by
              have hsc := hopt.2.1
              rw [Ranked.keyAt_zero, hrowAt0] at hsc
              simp only [Ranked.nextCost, List.getElem?_map,
                List.getElem?_eq_getElem hrow0_ne, Option.map_some, Option.getD_some,
                ← hbound_eq, Ranked.value] at hsc
              exact hsc
            have hother_key : key pieces.val idx = (overflow other.source, linefeeds other.source) := by
              unfold key
              rw [renderList_glue hEnc, subRows_texts hSub, rows_texts]
              have hs : other.source = glue (gapsAt pieces.val subRows idx) (itemTexts input.contents) := by
                simpa [hcOther, hgi] using (glue_module other).symm
              rw [← hs]
              exact scan_matches_rank other.source
            have hbound_le_other :
                bound.overflow.val ≤ overflow other.source ∧
                (bound.overflow.val = overflow other.source →
                  bound.linefeeds.val ≤ linefeeds other.source) := by
              have h1 := hkey_le.1
              have h2 := hkey_le.2.1
              rw [← hbound_key, hother_key] at h1 h2
              exact ⟨h1, h2⟩
            have hother_zero : violations frontend other = 0 := by
              apply (violations_zero_iff_choices frontend other).mpr
              simpa [hcOther] using subRows_choices hSub hchOther
            intro hbetter
            change Prod.Lex Nat.lt (Prod.Lex Nat.lt (Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)))
              (rank frontend other) (rank frontend m) at hbetter
            simp only [rank, hother_zero, hm_zero] at hbetter
            rcases lex_or hbetter with h0lt | ⟨_, hbetter⟩
            · omega
            cases r0 with
            | true =>
                have hsl : winner_score.overflow.val < bound.overflow.val ∨
                    (winner_score.overflow.val = bound.overflow.val ∧
                      winner_score.linefeeds.val < bound.linefeeds.val) := by
                  have hs := score_less_spec' winner_score bound
                  simpa [hr0_idx] using hs
                rcases lex_or hbetter with hov | ⟨heov, hbetter⟩
                · omega
                rcases lex_or hbetter with hlf | ⟨_, _⟩
                · omega
                · omega
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
                by_cases hoveq : winner_score.overflow = bound.overflow
                · simp only [hoveq, ↓reduceIte] at hcheck
                  by_cases hlfeq : winner_score.linefeeds = bound.linefeeds
                  · simp only [hlfeq, ↓reduceIte] at hcheck
                    have hbw : BreaksWorse winner_lf.val pieces.val := by
                      have hbs := breaks_strictly_worse_spec winner_lf pieces
                      simpa [hcheck] using hbs
                    rcases lex_or hbetter with hov | ⟨heov, hbetter⟩
                    · have : winner_score.overflow.val = bound.overflow.val := by rw [hoveq]
                      omega
                    rcases lex_or hbetter with hlf | ⟨helf, hbetter⟩
                    · have : winner_score.overflow.val = bound.overflow.val := by rw [hoveq]
                      have : winner_score.linefeeds.val = bound.linefeeds.val := by rw [hlfeq]
                      omega
                    -- Equal (overflow, linefeeds): compare breakCode via BreaksWorse.
                    have hcand : Candidate pieces.val (layout other.gaps input.contents.items) := by
                      have hc' := gapsAt_candidate' hEnc idx
                      have htexts : subRows.map Prod.snd =
                          (roleRows frontend input.contents).map Prod.snd := subRows_texts hSub
                      have he : layout (gapsAt pieces.val subRows idx) input.contents.items =
                          ⟨fun i => feeds ((gapsAt pieces.val subRows idx).getD i ""),
                            fun i => feeds ((subRows.map Prod.snd).getD i "")⟩ := by
                        simp only [layout, htexts, rows_texts, itemTexts_getD']
                      rw [← hgi, he]
                      exact hc'
                    have hplen : pieces.val.length = repaired.val.length := by
                      have h1 := encoding_length' hEnc
                      have h2 := subRows_length hSub
                      have h3 := encoding_length' hrepEnc
                      have h4 := subRows_length hrepSub
                      omega
                    have hmlen : m.gaps.length = pieces.val.length := by
                      rw [hm_gaps, gapsAt_length hrepEnc, hplen]
                    have holen : other.gaps.length = pieces.val.length := by
                      rw [← hgi, gapsAt_length hEnc]
                    have hblt : bitsCode m.gaps < bitsCode other.gaps :=
                      bitsCode_lt_of_breaksWorse m.gaps other.gaps winner_lf.val pieces.val
                        input.contents.items hmlen holen
                        (fun j hj hjw => hwlf j (by omega) hjw) hbw hcand
                    rw [breakCode_eq_bitsCode, breakCode_eq_bitsCode] at hbetter
                    rcases lex_or hbetter with hbr | ⟨hbreq, _⟩ <;> omega
                  · simp [hlfeq] at hcheck
                · simp [hoveq] at hcheck
      simp only [ht2, ↓reduceIte] at hcheck
      by_cases ht3 : step.tag = 3#u8
      · -- Tag 3: Split at flexible boundary k = step.arg0
        simp only [ht3, ↓reduceIte] at hcheck
        by_cases hkge : step.arg0 ≥ pieces.len
        · simp [hkge] at hcheck
        simp only [hkge, ↓reduceIte] at hcheck
        obtain ⟨pk, hpk, hcheck⟩ := bind_success hcheck
        cases hbrk : pk.broken with
        | none => simp [hbrk, core.option.Option.is_none] at hcheck
        | some bk =>
            simp only [hbrk, core.option.Option.is_none] at hcheck
            by_cases ha1 : step.arg1 ≤ index
            · simp [ha1] at hcheck
            simp only [ha1, ↓reduceIte] at hcheck
            by_cases ha2 : step.arg2 ≤ index
            · simp [ha2] at hcheck
            simp only [ha2, ↓reduceIte] at hcheck
            obtain ⟨flatBox, hflatBox, hcheck⟩ := bind_success hcheck
            obtain ⟨b1, hb1, hcheck⟩ := bind_success hcheck
            cases b1 with
            | false => simp at hcheck
            | true =>
                simp only [↓reduceIte] at hcheck
                obtain ⟨brokenBox, hbrokenBox, hcheck⟩ := bind_success hcheck
                have hFixedFlat : FixedAt pieces.val step.arg0.val false flatBox.val := by
                  have hf := fix_piece_spec pieces step.arg0 false
                  simpa [hflatBox] using hf
                have hFixedBroken : FixedAt pieces.val step.arg0.val true brokenBox.val := by
                  have hb := fix_piece_spec pieces step.arg0 true
                  simpa [hbrokenBox] using hb
                have hklt : step.arg0.val < pieces.val.length := by scalar_tac
                have hpk_eq : pieces.val[step.arg0.val] = pk := by
                  have h1 : pk = pieces.val[step.arg0.val] := by
                    have hi := Slice.index_usize_spec pieces step.arg0 (by scalar_tac)
                    simpa [hpk] using hi
                  exact h1.symm
                obtain ⟨fRows, bRows, hfEnc, hfSub, hbEnc, hbSub, hsplit⟩ :=
                  fixedAt_split hEnc step.arg0.val hklt bk (by simpa [hpk_eq] using hbrk)
                    hFixedFlat hFixedBroken
                rcases hsplit other.gaps hchOther with hchFlat | hchBroken
                · exact ih (steps.val.length - step.arg1.val) (by scalar_tac) step.arg1 rfl
                    flatBox.deref fRows (by simpa [deref_val] using hfEnc)
                    (subRows_trans hfSub hSub) hb1 other haOther hcOther hchFlat
                · exact ih (steps.val.length - step.arg2.val) (by scalar_tac) step.arg2 rfl
                    brokenBox.deref bRows (by simpa [deref_val] using hbEnc)
                    (subRows_trans hbSub hSub) hcheck other haOther hcOther hchBroken
      · simp [ht3] at hcheck

end CanonicalProof.Cover

