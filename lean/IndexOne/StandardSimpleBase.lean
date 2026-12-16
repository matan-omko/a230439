import IndexOne.MatrixSeaweed

/-!
# Adjacency of the simple roots

The indices start at zero. In D the last two roots attach to the same
vertex when the rank is at least three. At rank two they are disconnected.
-/
namespace Seaweed.Standard
open Family

def adjacent (X : Family) (r : ℕ) (i j : Fin r) : Prop :=
  if X = .D then
    (i.val + 1 = j.val ∧ j.val + 1 < r) ∨ (j.val + 1 = i.val ∧ i.val + 1 < r) ∨
    (i.val + 2 = j.val ∧ j.val + 1 = r) ∨ (j.val + 2 = i.val ∧ i.val + 1 = r)
  else i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem adjacent_symm (X : Family) (r : ℕ) (i j : Fin r) :
    adjacent X r i j ↔ adjacent X r j i := by
  unfold adjacent
  split <;> tauto

end Seaweed.Standard
