module

public import Batteries.Data.String.Lemmas
import all Init.Data.String.Legacy

public section

set_option maxHeartbeats 2000000

namespace CanonicalProof

theorem splitOnAux_lf (s : String) (b i : String.Pos.Raw) (acc : List String) :
    String.splitOnAux s "\n" b i 0 acc =
      String.splitAux s (· == '\n') b i acc := by
  have hg : (0 : String.Pos.Raw).get "\n" = '\n' := by decide
  have hn : (0 : String.Pos.Raw).next "\n" = ⟨1⟩ := by decide
  have he : (⟨1⟩ : String.Pos.Raw).atEnd "\n" = true := by decide
  conv => lhs; rw [String.splitOnAux]
  conv => rhs; rw [String.splitAux]
  simp only [dite_eq_ite]
  by_cases hend : i.atEnd s = true
  · simp [hend]
  · simp only [hend, hg]
    by_cases hmatch : i.get s = '\n'
    · have hreset : (i.next s).unoffsetBy ⟨1⟩ = i := by
        apply String.Pos.Raw.ext
        change i.byteIdx + (i.get s).utf8Size - 1 = i.byteIdx
        rw [hmatch, show '\n'.utf8Size = 1 by decide]
        omega
      simp only [hmatch, beq_self_eq_true, ↓reduceIte, hn, he, hreset]
      exact splitOnAux_lf s (i.next s) (i.next s) (b.extract s i :: acc)
    · have hreset : i.unoffsetBy 0 = i := by
        apply String.Pos.Raw.ext
        simp [String.Pos.Raw.unoffsetBy]
      simp only [beq_eq_false_iff_ne.mpr hmatch, hreset]
      exact splitOnAux_lf s b (i.next s) acc
termination_by s.rawEndPos.byteIdx - i.byteIdx
decreasing_by
  all_goals
    have hlt : i.byteIdx < s.rawEndPos.byteIdx := by
      simpa [String.Pos.Raw.atEnd] using hend
    have hnxt : i.byteIdx < (i.next s).byteIdx := String.Pos.Raw.lt_next s i
    omega

theorem splitOn_lf (s : String) :
    s.splitOn "\n" = (s.toList.splitOnP (· == '\n')).map String.ofList := by
  rw [String.splitOn]
  simp only [show ("\n" == "") = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [splitOnAux_lf]
  exact String.splitToList_of_valid s (· == '\n')

end CanonicalProof
