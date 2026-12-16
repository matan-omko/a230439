import IndexOne.BCDAction

/-!
# Opposite-root brackets of the concrete classical root vectors

The unit commutators produce differences, sums, and endpoint diagonals
for the three families. A short endpoint in B requires a factor of two
for the coroot normalization.
-/
noncomputable section
namespace Seaweed.Standard.Fold
open Module Family Matrix Seaweed.Classical
variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}

include hx
set_option maxHeartbeats 1200000 in
theorem opposite_diff (i j : Fin r) (h : i < j) :
    ⁅vec K X (.diff i j),(vec K X (.diff i j))ᵀ⁆ =
      diagonal K X r i - diagonal K X r j := by
  rw [LieRing.of_associative_ring_bracket]
  cases X <;> first | contradiction |
    (simp (disch := first | omega | simp only [size,mirror]; omega) [vec,diagonal,transpose_sub,unit_transpose,
      mul_sub,sub_mul,unit_mul_unit,mirror,if_neg,if_pos]; abel)

set_option maxHeartbeats 1200000 in
theorem opposite_plus (i j : Fin r) (h : i < j) :
    ⁅vec K X (.plus i j),(vec K X (.plus i j))ᵀ⁆ =
      diagonal K X r i + diagonal K X r j := by
  rw [LieRing.of_associative_ring_bracket]
  cases X <;> first | contradiction |
    (simp (disch := first | omega | simp only [size,mirror]; omega) [vec,diagonal,transpose_sub,transpose_add,unit_transpose,
      mul_sub,sub_mul,mul_add,add_mul,unit_mul_unit,mirror,if_neg,if_pos]; abel)

omit hx in
theorem opposite_tip (i : Fin r) (ht : Valid X (.tip i)) :
    ⁅vec K X (.tip i),(vec K X (.tip i))ᵀ⁆ = diagonal K X r i := by
  change X = .B ∨ X = .C at ht
  rw [LieRing.of_associative_ring_bracket]
  rcases ht with rfl|rfl <;>
    simp (disch := first | omega | simp only [size,mirror]; omega) [vec,diagonal,transpose_sub,unit_transpose,
      mul_sub,sub_mul,unit_mul_unit,mirror,if_neg,if_pos]; abel

end Seaweed.Standard.Fold
