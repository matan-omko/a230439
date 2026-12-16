import IndexOne.Kirillov
import Mathlib.Data.Matrix.Rank

/-!
# Coordinates of the Kirillov form

Each matrix entry is a linear combination of the values of the functional,
with coefficients given by the structure constants. The dimension of the
stabilizer is the nullity of this matrix.
-/
namespace Seaweed.Kirillov
open Module Matrix

variable {I L : Type} [Fintype I] (K : Type) [Field K] [LieRing L] [LieAlgebra K L]
  (b : Basis I K L)

theorem expand_bracket (f : Dual K L) (i j : I) :
    f ⁅b i, b j⁆ = ∑ t, (b.repr ⁅b i, b j⁆ t) * f (b t) := by
  simpa only [map_sum, map_smul, smul_eq_mul] using
    (congrArg f (b.sum_repr ⁅b i, b j⁆)).symm

theorem index_rank [FiniteDimensional K L] (f : Dual K L) :
    (Matrix.of fun i j => f ⁅b i, b j⁆).rank + finrank K (stabilizer f) = Fintype.card I := by
  classical
  have he : (Matrix.of fun i j => f ⁅b i, b j⁆) =
      (LinearMap.toMatrix b b.dualBasis (form f))ᵀ := by
    ext i j
    rw [Matrix.of_apply, transpose_apply, LinearMap.toMatrix_apply, Basis.dualBasis_repr,
      form_apply]
  rw [he, rank_transpose, rank_eq_finrank_range_toLin _ b.dualBasis b,
    toLin_toMatrix, stabilizer, LinearMap.finrank_range_add_finrank_ker,
    finrank_eq_card_basis b]

end Seaweed.Kirillov
