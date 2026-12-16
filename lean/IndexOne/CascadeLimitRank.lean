import Mathlib.Data.Matrix.Rank
import Mathlib.Algebra.Polynomial.Roots
import IndexOne.MinorLimitRank

/-!
# Specializing a matrix of polynomials

Over an infinite field some nonzero specialization has at least the
rank attained at zero. The proof compresses by arbitrary input and
output maps before taking a determinant, so it needs no choice of a
coordinate minor.
-/
namespace Seaweed.CascadeLimit
open Module Matrix Polynomial Kirillov.MinorLimit
noncomputable section
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

theorem compress (A : Matrix I J K) :
    ∃ (M : Matrix (Fin A.rank) I K) (N : Matrix J (Fin A.rank) K),
      (M * A * N).det ≠ 0 := by
  classical
  have h : ¬Test A.mulVecLin A.rank := by
    rw [test_iff]
    exact lt_irrefl A.rank
  unfold Test at h
  push_neg at h
  obtain ⟨u,v,h⟩ := h
  let M := LinearMap.toMatrix' (LinearMap.pi v)
  let N := Matrix.of fun j i => u i j
  refine ⟨M,N,?_⟩
  have he : M * A * N = Matrix.of fun i j => v i (A.mulVecLin (u j)) := by
    ext i j
    change ((M * A) *ᵥ u j) i = _
    rw [← Matrix.mulVec_mulVec]
    change (Matrix.toLin' M (A *ᵥ u j)) i = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  rwa [he]

private theorem nonzero_eval [Infinite K] (p : K[X]) (hp : p.eval 0 ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ p.eval t ≠ 0 := by
  by_contra! h
  have he : X * p = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro t
    rw [eval_mul, eval_X]
    by_cases ht : t = 0
    · rw [ht,zero_mul]
    · rw [h t ht,mul_zero]
  have hz := (mul_eq_zero.mp he).resolve_left X_ne_zero
  exact hp (by rw [hz,eval_zero])

omit [Fintype I] [Fintype J] in
private theorem eval_const (M : Matrix I J K) (t : K) :
    (M.map C).map (evalRingHom t) = M := by
  ext
  exact eval_C

theorem rank_specialize [Infinite K] (P : Matrix I J K[X]) :
    ∃ t : K, t ≠ 0 ∧ (P.map (evalRingHom 0)).rank ≤ (P.map (evalRingHom t)).rank := by
  obtain ⟨M,N,h⟩ := compress (P.map (evalRingHom 0))
  let p := (M.map C * P * N.map C).det
  have he (t : K) : p.eval t = (M * P.map (evalRingHom t) * N).det := by
    change evalRingHom t p = _
    simp only [p,RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,eval_const]
  obtain ⟨t,ht,ht'⟩ := nonzero_eval p (by rwa [he])
  rw [he] at ht'
  have hr := Matrix.rank_of_isUnit _
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht'))
  rw [Fintype.card_fin] at hr
  refine ⟨t,ht,?_⟩
  exact hr.symm.le.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

end
end Seaweed.CascadeLimit
