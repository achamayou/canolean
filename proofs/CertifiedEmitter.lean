import CoverProofs

/-!
# The formatter's output is canonical, with no parse of the output

`ranked_emitter_canonical` needs to know that Lean accepts the layout the
emitter chose. The formatter used to establish that by parsing its output.
Here it follows from the layout rules: the Rust core has checked that every
candidate layout satisfies the module's clauses (`verified_sound`), and
`LayoutContract` says that Lean accepts every such layout.

`certified_repaired_emitter_canonical` extends this across `Prepared::repair`:
the Rust core additionally verifies a cover certificate (`cover_verified`)
accounting for every layout of the unmodified `BoundaryRole` pieces as either
inside the repaired set, refuted by a necessary clause (`NecessaryContract`),
or strictly outranked by the emitted winner.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec
open canolean canonical_core
open CanonicalLeanSource CanonicalLeanSource.Layout

namespace CanonicalProof

theorem lfs_encode (s : String) : Layout.lfs (encode s) = feeds s := by
  simp only [Layout.lfs, encode, feeds, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply]
  rw [Bool.eq_iff_iff]
  simp

theorem encoding_length {pieces : List Piece} {rows : List Row} (h : Encoding pieces rows) :
    pieces.length = rows.length := by
  induction h <;> simp_all

/-- The text the specification reads from layout `index` is a candidate
    layout of the pieces. -/
theorem gapsAt_candidate {pieces : List Piece} {rows : List Row} (h : Encoding pieces rows)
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
      | zero => simp [gapsAt, Layout.Opt, hf, ht, lfs_encode]
      | succ i => simpa [gapsAt] using ih index i (by simpa using hi)
  | flexible p flat broken item b ps rows hf hb hbreak ht rest ih =>
      intro i hi
      simp only [gapsAt]
      split
      · cases i with
        | zero => simp [Layout.Opt, hf, ht, lfs_encode]
        | succ i => simpa using ih index i (by simpa using hi)
      · cases i with
        | zero => simp [Layout.Opt, hb, hbreak, ht, lfs_encode]
        | succ i => simpa using ih (index - ways ps) i (by simpa using hi)

theorem itemTexts_getD (contents : Contents) (i : Nat) :
    (itemTexts contents).getD i "" = (contents.items[i]?.map (·.text)).getD "" := by
  simp only [itemTexts, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]
  split
  · simp
  · rename_i hi
    rw [List.getElem?_eq_none (by omega : contents.items.length ≤ i)]
    cases h : i - contents.items.length <;> simp

/-- The layouts the specification reads from the candidate gaps are the
    candidate layouts the Rust core decides about. -/
theorem layout_candidate (frontend : Frontend) (contents : Contents) (pieces : List Piece)
    (hprofile : Encoding pieces (roleRows frontend contents)) (index : Nat) :
    Layout.Candidate pieces
      (layout (gapsAt pieces (roleRows frontend contents) index) contents.items) := by
  have h := gapsAt_candidate hprofile index
  have he : layout (gapsAt pieces (roleRows frontend contents) index) contents.items =
      ⟨fun i => feeds ((gapsAt pieces (roleRows frontend contents) index).getD i ""),
        fun i => feeds (((roleRows frontend contents).map Prod.snd).getD i "")⟩ := by
    simp only [layout, rows_texts, itemTexts_getD]
  rw [he]
  exact h

/-- Every separator the specification prefers is blank. -/
theorem separators_blank (empty : Bool) (role : BoundaryRole) :
    ∀ gap ∈ role.separators empty, blank gap := by
  have feed : ∀ c ∈ "\n".toList, c = '\n' := by simp
  have indented : ∀ n, blank ("\n" ++ String.ofList (List.replicate n ' ')) := by
    intro n c hc
    simp only [String.toList_append, String.toList_ofList, List.mem_append,
      List.mem_replicate] at hc
    rcases hc with hc | hc
    · exact .inr (feed c hc)
    · exact .inl hc.2
  intro gap hgap
  cases role <;> cases empty <;>
    simp only [BoundaryRole.separators, List.mem_cons, List.not_mem_nil,
      or_false, Bool.false_eq_true, ↓reduceIte] at hgap
  all_goals first
    | (subst hgap; first | exact indented _ | (unfold blank; simp))
    | (rcases hgap with rfl | rfl <;> first | exact indented _ | (unfold blank; simp))

theorem gapsAt_blank (frontend : Frontend) (contents : Contents) (pieces : List Piece)
    (hprofile : Encoding pieces (roleRows frontend contents)) (index : Nat) :
    ∀ gap ∈ gapsAt pieces (roleRows frontend contents) index, blank gap := by
  have hchoices := gapsAt_choices hprofile index
  intro gap hgap
  obtain ⟨row, hrow, hmem⟩ : ∃ row ∈ roleRows frontend contents, gap ∈ row.1 := by
    have h := List.forall₂_iff_get.mp hchoices
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hgap
    exact ⟨(roleRows frontend contents)[i]'(by omega), List.getElem_mem _,
      h.2 i (by omega) hi⟩
  obtain ⟨role, _, hrole⟩ := List.mem_map.mp (List.of_mem_zip hrow).1
  exact separators_blank contents.items.isEmpty role gap (hrole ▸ hmem)

/-- Lean accepts every candidate layout of a module whose clauses the Rust
    core has verified. -/
theorem certified_admissible (frontend : Frontend) (rules : Contents → List Clause)
    (contract : LayoutContract frontend rules) (input : Module)
    (accepted : Accepted frontend input)
    (pieces : Slice Piece) (clauses : Slice (Vec layout_core.Atom))
    (hprofile : Encoding pieces.val (roleRows frontend input.contents))
    (hrules : rules input.contents =
      clauses.val.map (fun clause => clause.val.map Layout.specAtom))
    (hverified : layout_core.verified pieces clauses = ok true) (index : Nat) :
    AdmissibleAt frontend input.contents pieces.val index := by
  have hlength : (gapsAt pieces.val (roleRows frontend input.contents) index).length =
      input.gaps.length := by
    rw [gapsAt_length hprofile, encoding_length hprofile, Module.gaps_length]
    simp [roleRows, itemTexts]
  refine contract input _ accepted hlength
    (gapsAt_blank frontend input.contents pieces.val hprofile index) ?_
  rw [hrules]
  intro clause hclause
  obtain ⟨checked, hchecked, rfl⟩ := List.mem_map.mp hclause
  obtain ⟨atom, hatom, hholds⟩ := Layout.verified_sound pieces clauses hverified _
    (layout_candidate frontend input.contents pieces.val hprofile index) checked hchecked
  exact ⟨Layout.specAtom atom, List.mem_map_of_mem hatom, hholds⟩

/--
What the formatter emits is the canonical source of its input, and no layout
is parsed to know it.

* `contract`: Lean accepts any blank re-layout of an accepted module that
  satisfies the module's clauses. This is the one assumption about Lean.
* `accepted`: Lean accepted the input.
* `hprofile`, `hrules`, `hsource`: the Rust driver hands the core the
  separators of the module's boundary roles, its items and its clauses, and
  emits the scalars the core returns.
* `hverified`, `hemit`: the two calls into the extracted Rust core succeed.
-/
theorem certified_emitter_canonical (frontend : Frontend) (rules : Contents → List Clause)
    (contract : LayoutContract frontend rules) (input : Module)
    (accepted : Accepted frontend input)
    (pieces : Slice Piece) (clauses : Slice (Vec layout_core.Atom))
    (rows : Slice (Vec Score)) (output : Vec U32) (bits : Vec Bool) (source : String)
    (hprofile : Encoding pieces.val (roleRows frontend input.contents))
    (hrules : rules input.contents =
      clauses.val.map (fun clause => clause.val.map Layout.specAtom))
    (hverified : layout_core.verified pieces clauses = ok true)
    (hemit : ranked_core.emit pieces rows = ok (some (output, bits)))
    (hsource : encode source = output.val) :
    CanonicalSource frontend input.contents source :=
  Ranked.ranked_emitter_canonical frontend input.contents pieces rows output bits source
    hprofile hemit hsource
    (certified_admissible frontend rules contract input accepted pieces clauses hprofile hrules
      hverified _)

/--
What the formatter emits after `Prepared::repair` is still the globally
canonical source of its input over all accepted layouts of the unmodified
`BoundaryRole` separators.

* `contract`, `hnec`: the sufficient and necessary sides of the parser contract.
* `accepted`: Lean accepted the input.
* `hprofile`: `original` encodes the unmodified `BoundaryRole.separators` of
  the module.
* `hcover`, `hverified`, `hemit`: the three calls into the extracted Rust core
  succeed (`cover_verified`, `verified`, `emit`).
-/
theorem certified_repaired_emitter_canonical
    (frontend : Frontend) (rules necessary : Contents → List Clause)
    (contract : LayoutContract frontend rules)
    (hnec : NecessaryContract frontend necessary)
    (input : Module) (accepted : Accepted frontend input)
    (original repaired : Slice Piece)
    (clauses necClauses : Slice (Vec layout_core.Atom))
    (rows : Slice (Vec Score)) (output : Vec U32) (bits : Vec Bool)
    (tables : Slice (Vec (Vec Score))) (steps : Slice layout_core.CoverStep)
    (source : String)
    (hprofile : Encoding original.val (roleRows frontend input.contents))
    (hrules : rules input.contents =
      clauses.val.map (fun clause => clause.val.map Layout.specAtom))
    (hnecRules : necessary input.contents =
      necClauses.val.map (fun clause => clause.val.map Layout.specAtom))
    (hcover : layout_core.cover_verified original repaired rows bits.deref necClauses tables steps =
      ok true)
    (hverified : layout_core.verified repaired clauses = ok true)
    (hemit : ranked_core.emit repaired rows = ok (some (output, bits)))
    (hsource : encode source = output.val) :
    CanonicalSource frontend input.contents source := by
  -- 1. Unpack `ranked_core.emit`.
  have hr := Ranked.emit_success repaired rows output bits hemit
  have htable : Ranked.TableGood repaired.val rows.val := hr.1
  have houtput : output.val = (Ranked.trace repaired.val rows.val 0).1 := hr.2.1
  have hbits : bits.val = (Ranked.trace repaired.val rows.val 0).2 := hr.2.2
  -- 2. Unpack `layout_core.cover_verified`.
  unfold layout_core.cover_verified at hcover
  obtain ⟨bref, hbref, hcover⟩ := bind_success hcover
  cases bref with
  | false => simp at hcover
  | true =>
      simp only [↓reduceIte] at hcover
      have href : original.val.length = repaired.val.length ∧
          ∀ j (hj : j < original.val.length) (hjr : j < repaired.val.length),
            Cover.PieceRefines original.val[j] repaired.val[j] := by
        have hs := Cover.refines_all_spec original repaired
        simpa [hbref] using hs
      obtain ⟨repRows, hrepEnc, hrepSub, hrepLawFn⟩ :=
        Cover.refines_encoding hprofile href.1 href.2
      have hrepLaw : BreakLaw repRows := hrepLawFn (rows_break_law frontend input.contents)
      by_cases hblen : bits.deref.len != repaired.len
      · simp [hblen] at hcover
      simp only [hblen] at hcover
      by_cases hrlen : rows.len = 0#usize
      · simp [hrlen] at hcover
      simp only [hrlen, ↓reduceIte] at hcover
      obtain ⟨row0, hrow0, hcover⟩ := bind_success hcover
      by_cases hr0len : row0.len = 0#usize
      · simp [hr0len] at hcover
      simp only [hr0len, ↓reduceIte] at hcover
      obtain ⟨winner_lf, hwlf_res, hcover⟩ := bind_success hcover
      obtain ⟨wscore, hwscore, hcover⟩ := bind_success hcover
      -- 3. Establish that the emitted layout of `repaired` is accepted.
      let winIdx := Ranked.optIndex repaired.val rows.val 0
      let winGaps := gapsAt repaired.val repRows winIdx
      have hwin_choices_rep : Choices repRows winGaps := gapsAt_choices hrepEnc winIdx
      have hwin_choices_orig : Choices (roleRows frontend input.contents) winGaps :=
        Cover.subRows_choices hrepSub hwin_choices_rep
      have hwin_len : winGaps.length = input.gaps.length := by
        rw [gapsAt_length hrepEnc, ← href.1, encoding_length hprofile, Module.gaps_length]
        simp [roleRows, itemTexts]
      have hwin_blank : ∀ gap ∈ winGaps, blank gap := by
        intro gap hgap
        have h := List.forall₂_iff_get.mp hwin_choices_orig
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hgap
        have hmem := h.2 i (by omega) hi
        have hrow := List.getElem_mem (l := roleRows frontend input.contents) (by omega : i < (roleRows frontend input.contents).length)
        obtain ⟨role, _, hrole⟩ := List.mem_map.mp (List.of_mem_zip hrow).1
        exact separators_blank input.contents.items.isEmpty role _ (hrole ▸ hmem)
      have hwin_cand : Layout.Candidate repaired.val (layout winGaps input.contents.items) := by
        have hc := gapsAt_candidate hrepEnc winIdx
        have htexts : repRows.map Prod.snd = (roleRows frontend input.contents).map Prod.snd :=
          Cover.subRows_texts hrepSub
        have he : layout winGaps input.contents.items =
            ⟨fun i => feeds (winGaps.getD i ""),
              fun i => feeds ((repRows.map Prod.snd).getD i "")⟩ := by
          simp only [layout, htexts, rows_texts, itemTexts_getD]
        rw [he]
        exact hc
      have hwin_sat : satisfies winGaps input.contents.items (rules input.contents) := by
        rw [hrules]
        intro clause hclause
        obtain ⟨checked, hchecked, rfl⟩ := List.mem_map.mp hclause
        obtain ⟨atom, hatom, hholds⟩ := Layout.verified_sound repaired clauses hverified _
          hwin_cand checked hchecked
        exact ⟨Layout.specAtom atom, List.mem_map_of_mem hatom, hholds⟩
      obtain ⟨m, hm_acc, hm_contents, hm_gaps⟩ :=
        contract input winGaps accepted hwin_len hwin_blank hwin_sat
      -- 4. Identify `m.source = source` and `violations frontend m = 0`.
      have hm_source : source = m.source := by
        apply encode_injective
        rw [hsource, houtput, Ranked.trace_text, renderList_glue hrepEnc,
          Cover.subRows_texts hrepSub, rows_texts]
        have hs : m.source = glue winGaps (itemTexts input.contents) := by
          simpa [hm_contents, hm_gaps] using (glue_module m).symm
        exact congrArg encode hs.symm
      have hm_zero : violations frontend m = 0 := by
        apply (violations_zero_iff_choices frontend m).mpr
        simpa [hm_contents, hm_gaps] using hwin_choices_orig
      -- 5. Show `m` is optimal among all `Choices repRows` layouts.
      have hi_opt := Ranked.optimum_index repaired.val rows.val 0 htable (by omega)
      have hm_key : key repaired.val winIdx = (overflow m.source, linefeeds m.source) := by
        unfold key
        rw [renderList_glue hrepEnc, Cover.subRows_texts hrepSub, rows_texts]
        have hs : m.source = glue winGaps (itemTexts input.contents) := by
          simpa [hm_contents, hm_gaps] using (glue_module m).symm
        rw [← hs]
        exact scan_matches_rank m.source
      have hm_rank : rank frontend m =
          (0, (key repaired.val winIdx).1, (key repaired.val winIdx).2,
            breakNumber repaired.val winIdx, sourceCode m.source) := by
        have hb : breakCode m = breakNumber repaired.val winIdx := by
          rw [breakCode_eq_bitsCode, hm_gaps]
          exact bitsCode_gapsAt hrepEnc hrepLaw winIdx
        rw [rank, hm_zero, congrArg Prod.fst hm_key, congrArg Prod.snd hm_key, hb]
      have hm_opt_rep : ∀ other, Accepted frontend other → other.contents = input.contents →
          Choices repRows other.gaps → ¬ Better frontend other m := by
        intro other _ hcOther hchRep hbetter
        obtain ⟨idx, hidx_lt, hgi⟩ := gapsAt_complete hrepEnc hchRep
        have hk := hi_opt.2.2 idx hidx_lt
        rw [Ranked.keyAt_zero, Ranked.keyAt_zero] at hk
        have ho_zero : violations frontend other = 0 := by
          apply (violations_zero_iff_choices frontend other).mpr
          simpa [hcOther] using Cover.subRows_choices hrepSub hchRep
        have ho_key : key repaired.val idx = (overflow other.source, linefeeds other.source) := by
          unfold key
          rw [renderList_glue hrepEnc, Cover.subRows_texts hrepSub, rows_texts]
          have hs : other.source = glue (gapsAt repaired.val repRows idx) (itemTexts input.contents) := by
            simpa [hcOther, hgi] using (glue_module other).symm
          rw [← hs]
          exact scan_matches_rank other.source
        have ho_rank : rank frontend other =
            (0, (key repaired.val idx).1, (key repaired.val idx).2,
              breakNumber repaired.val idx, sourceCode other.source) := by
          have hb : breakCode other = breakNumber repaired.val idx := by
            rw [breakCode_eq_bitsCode, ← hgi]
            exact bitsCode_gapsAt hrepEnc hrepLaw idx
          rw [rank, ho_zero, congrArg Prod.fst ho_key, congrArg Prod.snd ho_key, hb]
        change Prod.Lex Nat.lt (Prod.Lex Nat.lt (Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)))
          (rank frontend other) (rank frontend m) at hbetter
        rw [ho_rank, hm_rank] at hbetter
        have := keyLE_not_rankBetter repaired.val winIdx idx hidx_lt
          (fun n => sourceCode (glue (gapsAt repaired.val repRows n) (itemTexts input.contents)))
          hk
        have hso : other.source = glue (gapsAt repaired.val repRows idx) (itemTexts input.contents) := by
          simpa [hcOther, hgi] using (glue_module other).symm
        have hsm : m.source = glue (gapsAt repaired.val repRows winIdx) (itemTexts input.contents) := by
          simpa [hm_contents, hm_gaps] using (glue_module m).symm
        rw [hso, hsm] at hbetter
        exact this hbetter
      -- 6. Connect `wscore` and `winner_lf` to `m`.
      have hrows_ne : 0 < rows.val.length := by scalar_tac
      have hrow0_eq : row0 = rows.val[0] := by
        have hi := Slice.index_usize_spec rows 0#usize (by scalar_tac)
        simpa [hrow0] using hi
      have hrow0_ne : 0 < row0.val.length := by scalar_tac
      have hwscore_eq : wscore = row0.val[0] := Cover.vec_index_zero row0 wscore hrow0_ne hwscore
      have hws : wscore.overflow.val = overflow m.source ∧
          wscore.linefeeds.val = linefeeds m.source := by
        have hsc := hi_opt.2.1
        rw [Ranked.keyAt_zero] at hsc
        have hrowAt0 : Ranked.rowAt rows.val 0 = row0.val := by
          simp [Ranked.rowAt, hrows_ne, hrow0_eq]
        rw [hrowAt0] at hsc
        simp only [Ranked.nextCost, List.getElem?_map,
          List.getElem?_eq_getElem hrow0_ne, Option.map_some, Option.getD_some,
          ← hwscore_eq, Ranked.value] at hsc
        rw [hm_key] at hsc
        exact ⟨congrArg Prod.fst hsc, congrArg Prod.snd hsc⟩
      have hbits_len : bits.val.length = repaired.val.length := by
        rw [hbits, Cover.trace_bits_length]
      have hwlf_pre : Cover.WinnerLfPrefix repaired.val bits.val winner_lf.val repaired.val.length := by
        have hw := Cover.winner_linefeeds_spec repaired bits.deref (by simpa [deref_val] using hbits_len)
        simpa [hwlf_res, deref_val] using hw
      have hwlf : ∀ j (hj : j < repaired.val.length) (hjw : j < winner_lf.deref.val.length),
          winner_lf.deref.val[j] = (m.gaps[j]'(by
            rw [hm_gaps, gapsAt_length hrepEnc]; exact hj)).contains '\n' := by
        intro j hj hjw
        simp only [deref_val]
        rw [hwlf_pre.2 j hj hj (by omega) (by simpa [deref_val] using hjw)]
        have htr := Cover.winner_bits_trace repaired.val rows.val repRows hrepEnc 0 j hj
        have h2 := htr.2 (by rw [← hbits]; omega)
        simpa [hbits, hm_gaps, winGaps, winIdx] using h2
      -- 7. Apply `check_cover_step_sound` to rule out every zero-violation competitor.
      refine ⟨m, hm_contents, hm_source.symm, ?_⟩
      apply canonical_of_zero_minimum frontend m hm_acc hm_zero
      intro other haOther hcOther hzeroOther
      have hc' : other.contents = input.contents := hcOther.trans hm_contents
      have hchOrig : Choices (roleRows frontend input.contents) other.gaps := by
        simpa [hc'] using (violations_zero_iff_choices frontend other).mp hzeroOther
      exact Cover.check_cover_step_sound frontend necessary hnec input m accepted hm_contents hm_zero
        repaired repRows hrepEnc hrepSub rows htable hm_gaps wscore hws winner_lf.deref
        (by simpa [deref_val] using hwlf_pre.1) hwlf necClauses hnecRules tables steps hm_opt_rep
        0#usize original (roleRows frontend input.contents) hprofile (Cover.subRows_refl _)
        hcover other haOther hc' hchOrig

#print axioms certified_emitter_canonical
#print axioms certified_repaired_emitter_canonical

end CanonicalProof
