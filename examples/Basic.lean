/-- A binary tree carrying values at its leaves. -/
inductive Tree ( α : Type ) where
| leaf ( value : α )
| node ( left right : Tree α )
deriving Repr

def Tree.size : Tree α → Nat
| .leaf _ => 1
| .node l r => l.size+r.size

def Tree.mirror : Tree α → Tree α
| .leaf x => .leaf x
| .node l r => .node r.mirror l.mirror

theorem Tree.size_mirror ( t : Tree α ) : t.mirror.size = t.size := by
  induction t with
  | leaf x => rfl
  | node l r ihl ihr =>
      simp [mirror, size, ihl, ihr]
      exact Nat.add_comm r.size l.size
