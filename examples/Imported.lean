import Std

namespace Canolean.Examples

open Nat

/-- Preserve this documentation body exactly. -/
def transform (n : Nat) : Nat :=
  let step := n + 1
  if step = 0 then n else step + step

def predecessor : Nat → Nat := fun (n : Nat) => match n with
  | 0 => 0
  | k + 1 => k

theorem identityProof (p : Prop) : p → p := by
  intro h
  have hp : p := by
    exact h
  exact hp

theorem simplify (n : Nat) : n + 0 = n := by
  rw [Nat.add_zero]

theorem reflexivity (n : Nat) : n = n := by
  simp only

end Canolean.Examples
