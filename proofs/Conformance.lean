import CoreProofs
import RankBridge

open Aeneas Aeneas.Std Result WP
open Aeneas.Std.alloc.vec
open canolean canonical_core

set_option maxHeartbeats 2000000

namespace CanonicalProof

def encodeChar (c : Char) : U32 := ⟨c.val.toBitVec⟩

def encode (s : String) : List U32 := s.toList.map encodeChar

theorem encodeChar_injective : Function.Injective encodeChar := by
  intro a b h
  have hb := congrArg UScalar.bv h
  exact Char.ext (UInt32.eq_of_toBitVec_eq hb)

@[simp]
theorem encodeChar_lf : encodeChar '\n' = 10#u32 := by decide

@[simp]
theorem encodeChar_eq_lf (c : Char) : encodeChar c = 10#u32 ↔ c = '\n' := by
  rw [← encodeChar_lf]
  exact encodeChar_injective.eq_iff

theorem scan_shift (xs : List U32) (column overflow linefeeds a b : Nat) :
    scan xs column (overflow + a) (linefeeds + b) =
      let value := scan xs column overflow linefeeds
      (value.1 + a, value.2 + b) := by
  induction xs generalizing column overflow linefeeds with
  | nil => rfl
  | cons c cs ih =>
      simp only [scan]
      split <;> simp_all [Nat.add_assoc, Nat.add_comm]

theorem scan_splits (chars : List Char) (acc : List Char) :
    scan (chars.map encodeChar) acc.length (acc.length - 100) 0 =
      (((chars.splitOnPPrepend (· == '\n') acc).map (fun line => line.length - 100)).sum,
        (chars.filter (· == '\n')).length) := by
  induction chars generalizing acc with
  | nil => simp [scan]
  | cons c cs ih =>
      by_cases hc : c = '\n'
      · subst c
        have hs := scan_shift (cs.map encodeChar) 0 0 0 (acc.length - 100) 1
        simp only [Nat.zero_add] at hs
        simp only [List.map_cons, scan, encodeChar_lf, ↓reduceIte]
        have hz := ih []
        simp only [List.length_nil, Nat.zero_sub] at hz
        rw [hs, hz]
        simp [List.splitOnPPrepend_cons_eq_ite, Nat.add_comm]
      · have hp : acc.length - 100 + (if acc.length + 1 > 100 then 1 else 0) =
            acc.length + 1 - 100 := by split <;> omega
        simp only [List.map_cons, scan, encodeChar_eq_lf, hc, ↓reduceIte, hp]
        simpa [List.splitOnPPrepend_cons_eq_ite, hc] using ih (c :: acc)

theorem scan_matches_rank (source : String) :
    scan (encode source) 0 0 0 =
      (CanonicalLeanSource.overflow source, CanonicalLeanSource.linefeeds source) := by
  have hs := scan_splits source.toList []
  simpa [encode, CanonicalLeanSource.overflow, CanonicalLeanSource.linefeeds,
    splitOn_lf, List.map_map, Function.comp_def] using hs

@[simp]
theorem encode_append (a b : String) : encode (a ++ b) = encode a ++ encode b := by
  simp [encode]

@[simp]
theorem encode_empty : encode "" = [] := rfl

theorem encodeList_inj (xs ys : List Char)
    (h : xs.map encodeChar = ys.map encodeChar) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at h
          have hh := encodeChar_injective h.1
          have ht := ih ys h.2
          simp [hh, ht]

theorem encode_injective : Function.Injective encode := by
  intro a b h
  apply String.toList_injective
  exact encodeList_inj _ _ h

abbrev Row := List String × String

inductive Encoding : List Piece → List Row → Prop
  | nil : Encoding [] []
  | fixed (p : Piece) (flat item : String) (ps : List Piece) (rows : List Row)
      (hf : p.flat.val = encode flat) (hb : p.broken = none)
      (ht : p.item.val = encode item) (rest : Encoding ps rows) :
      Encoding (p :: ps) (([flat], item) :: rows)
  | flexible (p : Piece) (flat broken item : String) (b : Vec U32)
      (ps : List Piece) (rows : List Row)
      (hf : p.flat.val = encode flat) (hb : p.broken = some b)
      (hbreak : b.val = encode broken) (ht : p.item.val = encode item)
      (rest : Encoding ps rows) :
      Encoding (p :: ps) (([flat, broken], item) :: rows)

def gapsAt : List Piece → List Row → Nat → List String
  | _ :: ps, (flat :: broken :: [], _) :: rows, index =>
      if index < ways ps then flat :: gapsAt ps rows index
      else broken :: gapsAt ps rows (index - ways ps)
  | _ :: ps, (flat :: _, _) :: rows, index => flat :: gapsAt ps rows index
  | _, _, _ => []

def glue : List String → List String → String
  | gap :: gaps, item :: items => gap ++ item ++ glue gaps items
  | _, _ => ""

def Choices (rows : List Row) (gaps : List String) : Prop :=
  List.Forall₂ (fun row gap => gap ∈ row.1) rows gaps

theorem renderList_glue {pieces : List Piece} {rows : List Row}
    (h : Encoding pieces rows) (index : Nat) :
    renderList pieces index = encode (glue (gapsAt pieces rows index) (rows.map Prod.snd)) := by
  induction h generalizing index with
  | nil => simp [renderList, gapsAt, glue]
  | fixed p flat item ps rows hf hb ht rest ih =>
      simp [renderList, gapsAt, hb, hf, ht, glue, ih]
  | flexible p flat broken item b ps rows hf hb hbreak ht rest ih =>
      simp only [renderList, gapsAt, hb]
      split <;> simp_all [glue]

theorem gapsAt_choices {pieces : List Piece} {rows : List Row}
    (h : Encoding pieces rows) (index : Nat) :
    Choices rows (gapsAt pieces rows index) := by
  induction h generalizing index with
  | nil => exact .nil
  | fixed p flat item ps rows hf hb ht rest ih =>
      exact .cons (by simp) (ih index)
  | flexible p flat broken item b ps rows hf hb hbreak ht rest ih =>
      simp only [gapsAt]
      split <;> exact .cons (by simp) (ih _)

theorem gapsAt_complete {pieces : List Piece} {rows : List Row} {gaps : List String}
    (h : Encoding pieces rows) (hg : Choices rows gaps) :
    ∃ index, index < ways pieces ∧ gapsAt pieces rows index = gaps := by
  induction h generalizing gaps with
  | nil => cases hg; exact ⟨0, by simp [ways], rfl⟩
  | fixed p flat item ps rows hf hb ht rest ih =>
      cases hg with
      | cons hhead htail =>
          simp only [List.mem_singleton] at hhead
          subst hhead
          obtain ⟨i, hi, he⟩ := ih htail
          exact ⟨i, by simpa [ways, hb] using hi, by simp [gapsAt, he]⟩
  | flexible p flat broken item b ps rows hf hb hbreak ht rest ih =>
      cases hg with
      | cons hhead htail =>
          obtain ⟨i, hi, he⟩ := ih htail
          simp at hhead
          rcases hhead with hflat | hbroken
          · subst hflat
            exact ⟨i, by simp [ways, hb]; omega, by simp [gapsAt, hi, he]⟩
          · subst hbroken
            have hn : ¬ways ps + i < ways ps := by omega
            exact ⟨ways ps + i, by simp [ways, hb]; omega, by simp [gapsAt, hn, he]⟩

open CanonicalLeanSource

def itemTexts (contents : Contents) : List String :=
  contents.items.map Item.text ++ [""]

def roleRows (frontend : Frontend) (contents : Contents) : List Row :=
  ((List.ofFn (frontend.role contents)).map
    (BoundaryRole.separators contents.items.isEmpty)).zip (itemTexts contents)

theorem rows_texts (frontend : Frontend) (contents : Contents) :
    (roleRows frontend contents).map Prod.snd = itemTexts contents := by
  apply List.map_snd_zip
  simp [itemTexts]

theorem glue_module (m : Module) :
    glue m.gaps (itemTexts m.contents) = m.source := by
  obtain ⟨stx, fragments, trailing⟩ := m
  simp only [Module.gaps, Module.contents, Module.source, itemTexts]
  induction fragments with
  | nil => simp [glue]
  | cons fragment rest ih => simpa [glue] using congrArg (fragment.before ++ fragment.item.text ++ ·) ih

theorem zero_choices_list (empty : Bool) (roles : List BoundaryRole)
    (gaps texts : List String)
    (hg : roles.length = gaps.length) (ht : roles.length = texts.length) :
    ((roles.zip gaps).filter (fun (role, gap) => !(role.separators empty).contains gap)).length = 0 ↔
      Choices ((roles.map (BoundaryRole.separators empty)).zip texts) gaps := by
  induction roles generalizing gaps texts with
  | nil =>
      have hgn : gaps = [] := by simpa using hg.symm
      have htn : texts = [] := by simpa using ht.symm
      simp [hgn, htn, Choices]
  | cons role roles ih =>
      cases gaps with
      | nil => simp at hg
      | cons gap gaps =>
          cases texts with
          | nil => simp at ht
          | cons text texts =>
              have hg' : roles.length = gaps.length := by simpa using hg
              have ht' : roles.length = texts.length := by simpa using ht
              constructor
              · intro hz
                have hm : gap ∈ role.separators empty := by
                  by_contra hn
                  simp [hn] at hz
                have hz' :
                    ((roles.zip gaps).filter
                      (fun (role, gap) => !(role.separators empty).contains gap)).length = 0 := by
                  simpa [hm] using hz
                exact .cons hm ((ih gaps texts hg' ht').mp hz')
              · intro hc
                cases hc with
                | cons hm htail =>
                    have hz := (ih gaps texts hg' ht').mpr htail
                    simpa [hm] using hz

theorem violations_zero_iff_choices (frontend : Frontend) (m : Module) :
    violations frontend m = 0 ↔ Choices (roleRows frontend m.contents) m.gaps := by
  apply zero_choices_list
  · simp [Module.gaps_length]
  · simp [itemTexts]

theorem encode_contains_lf (s : String) :
    (encode s).contains 10#u32 = s.contains '\n' := by
  rw [String.contains_char_eq]
  apply Bool.eq_iff_iff.mpr
  simp [encode, List.mem_map]

def bitsCode : List String → Nat
  | [] => 0
  | gap :: gaps => (if gap.contains '\n' then 2 ^ gaps.length else 0) + bitsCode gaps

theorem fold_bitsCode (gaps : List String) (start : Nat) :
    gaps.foldl (fun n gap => 2 * n + if gap.contains '\n' then 1 else 0) start =
      start * 2 ^ gaps.length + bitsCode gaps := by
  induction gaps generalizing start with
  | nil => simp [bitsCode]
  | cons gap gaps ih =>
      simp only [List.foldl_cons, List.length_cons, ih, bitsCode, pow_succ]
      split <;> ring

theorem breakCode_eq_bitsCode (m : Module) : breakCode m = bitsCode m.gaps := by
  simpa [breakCode] using fold_bitsCode m.gaps 0

def BreakLaw (rows : List Row) : Prop :=
  ∀ row ∈ rows, ∀ flat broken, row.1 = [flat, broken] →
    flat.contains '\n' = false ∧ broken.contains '\n' = true

theorem separator_break_law (empty : Bool) (role : BoundaryRole) (flat broken : String)
    (h : role.separators empty = [flat, broken]) :
    flat.contains '\n' = false ∧ broken.contains '\n' = true := by
  cases role <;> simp_all [BoundaryRole.separators, String.contains_char_eq]
  all_goals
    rcases h with ⟨rfl, rfl⟩
    constructor
    · decide
    · simp only [String.toList_append]
      exact List.mem_append_left _ (by decide)

theorem rows_break_law (frontend : Frontend) (contents : Contents) :
    BreakLaw (roleRows frontend contents) := by
  intro row hrow flat broken he
  have hfst := (List.of_mem_zip hrow).1
  obtain ⟨role, hrole, hr⟩ := List.mem_map.mp hfst
  exact separator_break_law contents.items.isEmpty role flat broken (hr.trans he)

theorem gapsAt_length {pieces : List Piece} {rows : List Row}
    (h : Encoding pieces rows) (index : Nat) :
    (gapsAt pieces rows index).length = pieces.length := by
  induction h generalizing index with
  | nil => rfl
  | fixed p flat item ps rows hf hb ht rest ih => simp [gapsAt, ih]
  | flexible p flat broken item b ps rows hf hb hbreak ht rest ih =>
      simp only [gapsAt]
      split <;> simp [ih]

theorem bitsCode_gapsAt {pieces : List Piece} {rows : List Row}
    (h : Encoding pieces rows) (hlaw : BreakLaw rows) (index : Nat) :
    bitsCode (gapsAt pieces rows index) = breakNumber pieces index := by
  induction h generalizing index with
  | nil => rfl
  | fixed p flat item ps rows hf hb ht rest ih =>
      have htail : BreakLaw rows := by
        intro row hr
        exact hlaw row (by simp [hr])
      simp [gapsAt, bitsCode, breakNumber, hb, hf, encode, List.mem_map,
        gapsAt_length rest, ih htail]
  | flexible p flat broken item b ps rows hf hb hbreak ht rest ih =>
      have htail : BreakLaw rows := by
        intro row hr
        exact hlaw row (by simp [hr])
      have hbreaks := hlaw ([flat, broken], item) (by simp) flat broken rfl
      simp only [gapsAt, breakNumber, hb]
      split <;> simp_all [bitsCode, gapsAt_length rest]

theorem source_of_gaps (frontend : Frontend) (contents : Contents) (pieces : List Piece)
    (m : Module) (index : Nat)
    (hc : m.contents = contents)
    (hg : m.gaps = gapsAt pieces (roleRows frontend contents) index) :
    m.source = glue (gapsAt pieces (roleRows frontend contents) index) (itemTexts contents) := by
  simpa [hc, hg] using (glue_module m).symm

theorem key_of_module (frontend : Frontend) (contents : Contents) (pieces : List Piece)
    (hprofile : Encoding pieces (roleRows frontend contents)) (m : Module) (index : Nat)
    (hc : m.contents = contents)
    (hg : m.gaps = gapsAt pieces (roleRows frontend contents) index) :
    key pieces index = (overflow m.source, linefeeds m.source) := by
  unfold key
  rw [renderList_glue hprofile, rows_texts]
  rw [← source_of_gaps frontend contents pieces m index hc hg]
  exact scan_matches_rank m.source

def sourceAt (frontend : Frontend) (contents : Contents) (pieces : List Piece) (index : Nat) :
    String :=
  glue (gapsAt pieces (roleRows frontend contents) index) (itemTexts contents)

theorem rank_of_module (frontend : Frontend) (contents : Contents) (pieces : List Piece)
    (hprofile : Encoding pieces (roleRows frontend contents)) (m : Module) (index : Nat)
    (hc : m.contents = contents)
    (hg : m.gaps = gapsAt pieces (roleRows frontend contents) index)
    (hz : violations frontend m = 0) :
    rank frontend m =
      (0, (key pieces index).1, (key pieces index).2, breakNumber pieces index,
        sourceCode (sourceAt frontend contents pieces index)) := by
  have hk := key_of_module frontend contents pieces hprofile m index hc hg
  have hb : breakCode m = breakNumber pieces index := by
    rw [breakCode_eq_bitsCode, hg]
    exact bitsCode_gapsAt hprofile (rows_break_law frontend contents) index
  have ho := congrArg Prod.fst hk
  have hl := congrArg Prod.snd hk
  rw [rank, hz, ho, hl, hb, source_of_gaps frontend contents pieces m index hc hg]
  rfl

theorem lex_or {α} {r : α → α → Prop} {a b : Nat} {x y : α}
    (h : Prod.Lex Nat.lt r (a, x) (b, y)) :
    a < b ∨ (a = b ∧ r x y) := by
  cases h
  · exact .inl (by assumption)
  · exact .inr ⟨rfl, by assumption⟩

theorem keyLE_not_rankBetter (pieces : List Piece) (winner index : Nat)
    (hi : index < ways pieces) (code : Nat → Nat)
    (hkey : keyLE (key pieces winner) winner (key pieces index) index) :
    ¬Prod.Lex Nat.lt (Prod.Lex Nat.lt (Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)))
      (0, (key pieces index).1, (key pieces index).2, breakNumber pieces index, code index)
      (0, (key pieces winner).1, (key pieces winner).2, breakNumber pieces winner, code winner) := by
  intro h
  rcases lex_or h with hzero | ⟨_, h⟩
  · omega
  rcases lex_or h with hov | ⟨heov, h⟩
  · exact False.elim (Nat.not_lt_of_ge hkey.1 hov)
  rcases lex_or h with hlf | ⟨helf, h⟩
  · exact False.elim (Nat.not_lt_of_ge (hkey.2.1 heov.symm) hlf)
  have hidx : winner ≤ index := hkey.2.2 heov.symm helf.symm
  by_cases he : winner = index
  · subst index
    rcases lex_or h with hbreak | ⟨_, hcode⟩
    · exact Nat.lt_irrefl _ hbreak
    · exact Nat.lt_irrefl _ hcode
  · have hlt : winner < index := by omega
    have hb := breakNumber_strictMono pieces hlt hi
    rcases lex_or h with hbreak | ⟨hebreak, _⟩ <;> omega

def AdmissibleAt (frontend : Frontend) (contents : Contents) (pieces : List Piece)
    (index : Nat) : Prop :=
  ∃ m, Accepted frontend m ∧ m.contents = contents ∧
    m.gaps = gapsAt pieces (roleRows frontend contents) index

end CanonicalProof
