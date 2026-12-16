import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Differentiating determinants

The Leibniz expansion works over an arbitrary commutative algebra. In
particular it applies even when the matrix is singular, and to empty minors.
-/
namespace Seaweed.LieDeriv

open Finset Matrix

variable {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [DecidableEq ι] (δ : Derivation K A A)

private theorem deriv_prod (s : Finset ι) (f : ι → A) :
    δ (∏ i ∈ s, f i) = ∑ i ∈ s, ∏ j ∈ s, if j = i then δ (f j) else f j := by
  induction s using Finset.induction_on with
  | empty => simp [δ.map_one_eq_zero]
  | @insert a s ha ih =>
    rw [prod_insert ha, δ.leibniz, ih, smul_eq_mul, smul_eq_mul, add_comm,
      mul_comm _ (δ (f a)), sum_insert ha, prod_insert ha, if_pos rfl, mul_sum]
    congr 1
    · congr 1
      exact prod_congr rfl fun j hj => (if_neg (show j ≠ a from fun h => ha (h ▸ hj))).symm
    · refine sum_congr rfl fun i hi => ?_
      rw [prod_insert ha, if_neg (show a ≠ i from fun h => ha (h.symm ▸ hi))]

variable [Fintype ι]

/-- Differentiation acts on one column at a time. -/
theorem deriv_det_col (M : Matrix ι ι A) :
    δ M.det = ∑ j, (M.updateCol j (fun i => δ (M i j))).det := by
  simp only [det_apply', map_sum, δ.leibniz, δ.map_intCast, smul_eq_mul, mul_zero, add_zero,
    deriv_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
  refine prod_congr rfl fun i _ => ?_
  rw [Matrix.updateCol_apply]
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

/-- The row formula follows by transposition. -/
theorem deriv_det_row (M : Matrix ι ι A) :
    δ M.det = ∑ i, (M.updateRow i (fun j => δ (M i j))).det := by
  simpa only [det_transpose, transpose_apply, updateCol_transpose] using deriv_det_col δ Mᵀ

end Seaweed.LieDeriv
