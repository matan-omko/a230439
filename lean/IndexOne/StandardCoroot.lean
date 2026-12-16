import IndexOne.StandardSimplePos
import IndexOne.StandardCenterWeights

/-!
# Opposite simple-root brackets in the classical matrix models

Along a chain the bracket is the difference of consecutive diagonal
generators. At the last node it is the diagonal generator itself in
A, B and C, and the sum of the two final generators in D. These are
the formulas for the matrix units as normalized in MatrixSeaweed.
-/
namespace Seaweed.Standard
open Family Matrix
variable (K : Type) [Field K] (X : Family) (r : ℕ)

set_option maxHeartbeats 1800000 in
theorem coroot_chain (i : Fin r) (hi : i.val+1 < r) :
    ⁅positive K X r i,(positive K X r i)ᵀ⁆ =
      diagonal K X r i - diagonal K X r ⟨i.val+1,hi⟩ := by
  rw [LieRing.of_associative_ring_bracket]
  cases X <;>
    simp (disch := first | omega | simp only [size]; omega)
      [positive, Standard.diagonal, transpose_sub, unit_transpose, mul_sub, sub_mul,
        unit_mul_unit, mirror, if_neg, if_pos] <;> abel

set_option maxHeartbeats 1800000 in
theorem coroot_last (i : Fin r) (hi : i.val+1 = r) (hX : X ≠ .D) :
    ⁅positive K X r i,(positive K X r i)ᵀ⁆ = diagonal K X r i := by
  rw [LieRing.of_associative_ring_bracket]
  cases X
  · simp (disch := first | omega | simp only [size]; omega)
      [positive, Standard.diagonal, unit_transpose, unit_mul_unit, hi, if_pos]
  · have hm : mirror .B r r = r := by simp only [mirror,size]; omega
    simp (disch := first | omega | simp only [size,mirror]; omega)
      [positive, Standard.diagonal, transpose_sub, unit_transpose, mul_sub, sub_mul,
        unit_mul_unit, hi, hm, if_neg, if_pos]
    abel
  · simp (disch := first | omega | simp only [size]; omega)
      [positive, Standard.diagonal, unit_transpose, unit_mul_unit, hi, mirror, if_pos]
  · exact (hX rfl).elim

set_option maxHeartbeats 1200000 in
theorem coroot_fork (hr : 2 ≤ r) (i : Fin r) (hi : i.val+1 = r) :
    ⁅positive K .D r i,(positive K .D r i)ᵀ⁆ =
      diagonal K .D r ⟨r-2,by omega⟩ + diagonal K .D r i := by
  rw [LieRing.of_associative_ring_bracket]
  simp (disch := first | omega | simp only [size]; omega)
    [positive, Standard.diagonal, transpose_sub, unit_transpose, mul_sub, sub_mul,
      unit_mul_unit, hi, mirror, if_pos, if_neg]
  abel

theorem coroot_mem (hr : X.startsAt ≤ r) (i : Fin r) :
    ⁅positive K X r i,(positive K X r i)ᵀ⁆ ∈ cartanSpan K X r := by
  have hd (j : Fin r) : diagonal K X r j ∈ cartanSpan K X r :=
    Submodule.subset_span ⟨j,rfl⟩
  by_cases hi : i.val+1 < r
  · rw [coroot_chain K X r i hi]
    exact (cartanSpan K X r).sub_mem (hd i) (hd _)
  have hl : i.val+1 = r := by omega
  by_cases hx : X = .D
  · subst X
    rw [coroot_fork K r hr i hl]
    exact (cartanSpan K .D r).add_mem (hd _) (hd i)
  · rw [coroot_last K X r i hl hx]
    exact hd i

end Seaweed.Standard
