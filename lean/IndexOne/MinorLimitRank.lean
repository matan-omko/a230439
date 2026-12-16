import IndexOne.ProjectedAdjoint
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Rank via arbitrary square minors

Allow arbitrary input vectors and output functionals. This basis-free
test works equally well on a quotient and on its identification with
a dual space.
-/
namespace Seaweed.Kirillov.MinorLimit
open Module LinearMap

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

/-- Every square minor of size `k` vanishes. -/
def Test (f : U →ₗ[K] V) (k : ℕ) : Prop :=
  ∀ (u : Fin k → U) (v : Fin k → Dual K V),
    Matrix.det (Matrix.of fun i j => v i (f (u j))) = 0

theorem test_iff (f : U →ₗ[K] V) (k : ℕ) [FiniteDimensional K V] :
    Test f k ↔ finrank K (range f) < k := by
  constructor
  · intro h
    by_contra! hk
    let b := finBasis K (range f)
    let e := Fin.castLE hk
    choose u hu using fun j : Fin k =>
      show ∃ u : U, f u = (b (e j) : V) from (b (e j)).property
    choose v hv using fun i : Fin k => (b.coord (e i)).exists_extend
    have hone : (Matrix.of fun i j => v i (f (u j))) = 1 := by
      ext i j
      rw [Matrix.of_apply, hu]
      change (v i ∘ₗ (range f).subtype) (b (e j)) = _
      rw [hv, Basis.coord_apply, Basis.repr_self_apply, Matrix.one_apply]
      simp only [e, (Fin.castLE_injective hk).eq_iff, eq_comm]
    have := h u v
    rw [hone, Matrix.det_one] at this
    exact one_ne_zero this
  · intro hk u v
    by_contra hn
    have hi : LinearIndependent K (fun j => f.rangeRestrict (u j)) :=
      LinearIndependent.of_comp ((LinearMap.pi v).comp (range f).subtype)
        (Matrix.linearIndependent_cols_of_det_ne_zero hn)
    have := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    exact not_le_of_gt hk this

/-- At size `dim U - δ + 1`, the test is precisely a lower bound on nullity. -/
theorem test_iff_ker [FiniteDimensional K U] [FiniteDimensional K V]
    (f : U →ₗ[K] V) {δ : ℕ} (hδ : δ ≤ finrank K U) :
    Test f (finrank K U - δ + 1) ↔ δ ≤ finrank K (ker f) := by
  rw [test_iff]
  have := f.finrank_range_add_finrank_ker
  omega

end Seaweed.Kirillov.MinorLimit
