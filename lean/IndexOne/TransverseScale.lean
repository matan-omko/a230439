import IndexOne.Transverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Polynomial.Roots

/-!
# A transverse lift over an infinite field

For the scaling parameter a the residual map is
`diag(a^(-dy)) A - C diag(a^dx) B C`. Postcomposing by the inverse of
its first term gives an endomorphism polynomial in a with constant term
the identity. Evaluating at a square allows the real scaling to be
positive. This argument also applies to empty root systems.
-/

noncomputable section
namespace Seaweed.Transverse
open Module LinearMap

variable {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def scale (u : ι → K) : Module.End K (ι → K) := (Matrix.diagonal u).toLin'

@[simp] theorem scale_apply (u v : ι → K) (i : ι) : scale u v i = u i * v i :=
  Matrix.mulVec_diagonal u v i

variable (C : (ι → K) →ₗ[K] (κ → K)) (A : (ι → K) ≃ₗ[K] (κ → K))
  (B : (κ → K) →ₗ[K] (ι → K))

/-- Rescale the residual equation to avoid inverse powers. -/
def normalized (u : ι → K) (v : κ → K) : Module.End K (ι → K) :=
  LinearMap.id - A.symm.toLinearMap ∘ₗ scale v ∘ₗ C ∘ₗ scale u ∘ₗ B ∘ₗ C

theorem residual_bijective (u : ι → K) (v : κ → K) (hv : ∀ j, v j ≠ 0)
    (hd : (normalized C A B u v).det ≠ 0) :
    Function.Bijective (residual C (scale v⁻¹ ∘ₗ A.toLinearMap) (scale u ∘ₗ B)) := by
  suffices hi : Function.Injective (residual C (scale v⁻¹ ∘ₗ A.toLinearMap) (scale u ∘ₗ B)) from
    ⟨hi, (injective_iff_surjective_of_finrank_eq_finrank A.finrank_eq).mp hi⟩
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro x hx
  rw [residual_apply, sub_eq_zero] at hx
  apply ((normalized C A B u v).equivOfDetNeZero hd).injective
  change normalized C A B u v x = normalized C A B u v 0
  rw [map_zero, normalized, sub_apply, id_apply, sub_eq_zero]
  change x = A.symm (scale v (C ((scale u ∘ₗ B) (C x))))
  rw [← hx, LinearMap.comp_apply, LinearEquiv.eq_symm_apply]
  ext j
  simp [hv]

variable (dx : ι → ℕ) (dy : κ → ℕ)

private def testPolynomial : Polynomial K :=
  Matrix.det (1 - (toMatrix' A.symm.toLinearMap).map Polynomial.C *
    (Matrix.diagonal (fun j => (Polynomial.X ^ 2) ^ dy j) *
    ((toMatrix' C).map Polynomial.C *
    (Matrix.diagonal (fun i => (Polynomial.X ^ 2) ^ dx i) *
    ((toMatrix' B).map Polynomial.C * (toMatrix' C).map Polynomial.C)))))

private theorem eval_const {m n : Type*} (M : Matrix m n K) (z : K) :
    (M.map Polynomial.C).map (Polynomial.evalRingHom z) = M := by
  ext
  simp

private theorem eval_test (z : K) :
    (testPolynomial C A B dx dy).eval z =
      (normalized C A B (fun i => (z^2) ^ dx i) (fun j => (z^2) ^ dy j)).det := by
  let f := Polynomial.evalRingHom z
  change f (testPolynomial C A B dx dy) = _
  rw [testPolynomial, f.map_det, map_sub, map_one, f.mapMatrix_apply, ← det_toMatrix']
  simp only [Matrix.map_mul, Matrix.diagonal_map (map_zero f), map_pow, f,
    eval_const,
    normalized, map_sub, toMatrix'_id, toMatrix'_comp, scale, toMatrix'_toLin']
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X]

private theorem test_nonzero (hx : ∀ i, 0 < dx i) : testPolynomial C A B dx dy ≠ 0 := by
  have he : normalized C A B (fun i => ((0 : K)^2) ^ dx i) (fun j => ((0 : K)^2) ^ dy j) =
      LinearMap.id := by
    have hs : scale (fun i => ((0 : K)^2) ^ dx i) = 0 := by
      ext x i
      simp [zero_pow (hx i).ne']
    rw [normalized, hs]
    simp
  intro h
  have e := eval_test C A B dx dy 0
  rw [h, he, Polynomial.eval_zero, det_id] at e
  exact zero_ne_one e

/-- A nonzero square parameter avoiding all the roots of the test determinant. -/
theorem exists_residual [Infinite K] (hx : ∀ i, 0 < dx i) :
    ∃ z : K, z ≠ 0 ∧ Function.Bijective
      (residual C (scale (fun j => (z^2) ^ dy j)⁻¹ ∘ₗ A.toLinearMap)
        (scale (fun i => (z^2) ^ dx i) ∘ₗ B)) := by
  have h : ∃ z : K, z ≠ 0 ∧ (testPolynomial C A B dx dy).eval z ≠ 0 := by
    by_contra! hn
    apply mul_ne_zero Polynomial.X_ne_zero (test_nonzero C A B dx dy hx)
    apply Polynomial.funext
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · simp [hn z hz]
  obtain ⟨z, hz, hp⟩ := h
  rw [eval_test] at hp
  exact ⟨z, hz, residual_bijective C A B _ _ (fun j => pow_ne_zero _ (pow_ne_zero _ hz)) hp⟩

variable {H : Type*} [AddCommGroup H] [Module K H]

/-- An arbitrary diagonal action, trivial on the two Cartan coordinates. -/
def diagonalAction (H : Type*) [AddCommGroup H] [Module K H] (u : ι → K) (v : κ → K) :
    Module.End K (Double H (ι → K) (κ → K)) where
  toFun z := (z.1, scale u z.2.1, scale v z.2.2)
  map_add' := by intro x y; simp
  map_smul' := by intro k x; simp

variable (s t : Module.End K H)

theorem scaled_exchange (u : ι → K) (v : κ → K) :
    diagonalAction H u v ∘ₗ exchange s t A.toLinearMap B =
      exchange s t (scale v ∘ₗ A.toLinearMap) (scale u ∘ₗ B) := rfl

/-- Before any transversality assumption the common Cartan subspace
already gives a lower bound for all diagonal scalings. -/
theorem scaled_lower_bound [FiniteDimensional K H] (hs : Function.Injective s)
    (u : ι → K) (v : κ → K) :
    finrank K (ker (s - t)) ≤ finrank K (q H C ⊓
      (q H C).map (diagonalAction H u v ∘ₗ exchange s t A.toLinearMap B) :
      Submodule K (Double H (ι → K) (κ → K))) := by
  rw [scaled_exchange]
  exact defect_le s t C _ _ hs

theorem scaled_conclusion (hs : Function.Injective s)
    (u : ι → K) (v : κ → K) (hv : ∀ j, v j ≠ 0) (hd : (normalized C A B u v).det ≠ 0) :
    Conclusion (q H C) (cartan K H (ι → K) (κ → K))
      (diagonalAction H u v⁻¹ ∘ₗ exchange s t A.toLinearMap B) (finrank K (ker (s - t))) := by
  rw [scaled_exchange]
  exact conclusion s t C _ _ hs (residual_bijective C A B u v hv hd)

/-- Positive X weights suffice since the inverse Y weights have
nonnegative exponents in the normalized equation. -/
theorem exists_scaled [Infinite K] (hs : Function.Injective s) (hx : ∀ i, 0 < dx i) :
    ∃ z : K, z ≠ 0 ∧ Conclusion (q H C) (cartan K H (ι → K) (κ → K))
      (diagonalAction H (fun i => (z^2) ^ dx i) (fun j => (z^2) ^ dy j)⁻¹ ∘ₗ
        exchange s t A.toLinearMap B) (finrank K (ker (s - t))) := by
  obtain ⟨z, hz, h⟩ := exists_residual C A B dx dy hx
  refine ⟨z, hz, ?_⟩
  rw [scaled_exchange]
  exact conclusion s t C _ _ hs h

end Seaweed.Transverse
