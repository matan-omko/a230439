import IndexOne.BCDPattern
import Mathlib.Algebra.Lie.SkewAdjoint

/-!
# Classical matrix Lie algebras in reflected coordinates

The split form has ones on the antidiagonal except for the lower half in
type C, where the entries are negative. With no omitted nodes the matrix
generators span exactly Mathlib's Lie subalgebra of skew-adjoint matrices.
-/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix

variable (K : Type) [Field K] (X : Family) {r : ℕ}

theorem form_apply (i j : Point X r) :
    formM K X r i j = if i.val + j.val + 1 = size X r then
      (if X = .C ∧ r ≤ i.val then -1 else 1) else 0 := by
  have h : i.rev = j ↔ i.val + j.val + 1 = size X r := by
    rw [Fin.ext_iff, Fin.val_rev]
    omega
  simp only [formM, Matrix.of_apply, h, eps]

theorem form_isUnit (r : ℕ) : IsUnit (formM K X r) :=
  ⟨⟨_, _, form_right_inverse K X r, form_left_inverse K X r⟩, rfl⟩

theorem form_inv (r : ℕ) : (formM K X r)⁻¹ = (formM K X r)ᵀ :=
  Matrix.inv_eq_left_inv (form_left_inverse K X r)

theorem form_nondegenerate (r : ℕ) : (formM K X r).Nondegenerate :=
  Matrix.nondegenerate_of_det_ne_zero
    ((Matrix.isUnit_iff_isUnit_det _).mp (form_isUnit K X r)).ne_zero

theorem mem_skewAdjoint_iff (m : Mat K X r) :
    m ∈ skewAdjointMatricesLieSubalgebra (formM K X r) ↔
      mᵀ * formM K X r + formM K X r * m = 0 := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, add_eq_zero_iff_eq_neg]

variable [CharZero K] (hx : X ≠ .A) (hr : X.startsAt ≤ r)
include hx hr

theorem algebra_le_skewAdjoint (p : Pair r) :
    algebra K X r p ≤ skewAdjointMatricesLieSubalgebra (formM K X r) := by
  intro m hm
  exact (mem_skewAdjoint_iff K X m).mpr ((mem_iff K X hx hr p m).mp hm).1

theorem full_eq_skewAdjoint :
    algebra K X r (fun _ => false, fun _ => false) =
      skewAdjointMatricesLieSubalgebra (formM K X r) := by
  apply LieSubalgebra.ext
  intro m
  rw [mem_skewAdjoint_iff, ← ambient_iff_form K X hx]
  change m ∈ (algebra K X r _).toSubmodule ↔ _
  rw [← span_eq K X hx hr]
  rfl

end Seaweed.Standard.Fold
