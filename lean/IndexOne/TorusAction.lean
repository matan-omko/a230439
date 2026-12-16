import IndexOne.LieTransportBase
import IndexOne.LieComm
import IndexOne.NormedLieSpace
import IndexOne.TransverseScale
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Exponential realization of the diagonal torus action

Use the scalar power series on each eigen-coordinate of the adjoint action.
A nonzero square has a logarithm both in the real and in the complex case.
Thus the parameter in the polynomial transversality argument always gives
an actual left exponential.
-/
namespace Seaweed.Transverse
open NormedSpace Module LieDeriv

variable {K : Type*} [RCLike K]

/-- A nonzero square has a logarithm over any real-like or complex-like field. -/
theorem log_square (z : K) (hz : z ≠ 0) : ∃ t : K, exp K t = z^2 := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with hi | hi
  · let e := RCLike.realRingEquiv hi
    have hc : Continuous e := (RCLike.realLinearIsometryEquiv hi).continuous
    refine ⟨e.symm (Real.log (e z ^ 2)), e.injective ?_⟩
    rw [exp_eq_exp K ℝ K,map_exp ℝ e hc,RingEquiv.apply_symm_apply,
      ← Real.exp_eq_exp_ℝ,Real.exp_log (sq_pos_of_ne_zero ((map_ne_zero_iff e e.injective).mpr hz)), map_pow]
  · let e := RCLike.complexRingEquiv hi
    have hc : Continuous e := (RCLike.complexLinearIsometryEquiv hi).continuous
    refine ⟨e.symm (Complex.log (e z ^ 2)), e.injective ?_⟩
    rw [exp_eq_exp K ℝ K,map_exp ℝ e hc,RingEquiv.apply_symm_apply,
      exp_ℝ_ℂ_eq_exp_ℂ_ℂ,← Complex.exp_eq_exp_ℂ,Complex.exp_log (pow_ne_zero _ ((map_ne_zero_iff e e.injective).mpr hz)),map_pow]

section Coordinates

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace K D] [FiniteDimensional K D]

theorem exp_eigen_coord (A : End K D) (u : Module.Dual K D) (s : K)
    (hu : ∀ x, u (A x) = s * u x) (x : D) : u (expEnd A x) = exp K s * u x := by
  letI := FiniteDimensional.complete K D
  let e := End.toContinuousLinearMap (𝕜 := K) D
  let φ : (D →L[K] D) →L[K] K :=
    (LinearMap.toContinuousLinearMap u).comp (ContinuousLinearMap.apply K D x)
  have he (n : ℕ) : φ (e A ^ n) = s ^ n * u x := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ' s,mul_assoc,← ih]
      exact hu _
  have h := φ.hasSum (exp_series_hasSum_exp' (𝕂 := K) (e A))
  simp only [map_smul,he,smul_eq_mul,← mul_assoc] at h
  exact h.unique ((exp_series_hasSum_exp' (𝕂 := K) s).mul_right (u x))

/-- Vector-valued coordinates need no chosen norm on their target. -/
theorem exp_eigen_map {E : Type*} [AddCommGroup E] [Module K E]
    (A : End K D) (u : D →ₗ[K] E) (s : K) (hu : ∀ x, u (A x) = s • u x) (x : D) :
    u (expEnd A x) = exp K s • u x := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  rw [map_sub,sub_eq_zero,map_smul,smul_eq_mul]
  exact exp_eigen_coord A (φ.comp u) s (by intro y; rw [LinearMap.comp_apply,hu,map_smul]; rfl) x

end Coordinates

open LinearMap

variable {D H ι κ : Type*} [NormedLieRing D] [NormedLieSpace K D] [FiniteDimensional K D]
    [AddCommGroup H] [Module K H] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Exponentiating the signed weights acts by opposite powers on the two
root spaces, and trivially on both Cartan coordinates. -/
theorem exp_diagonal (e : D ≃ₗ[K] Double H (ι → K) (κ → K)) (h : D)
    (dx : ι → ℕ) (dy : κ → ℕ)
    (hdiag : ∀ x : D, e ⁅h,x⁆ = (0, (fun i => (dx i : K) * (e x).2.1 i),
      fun j => -(dy j : K) * (e x).2.2 j)) (t : K) :
    expEnd (adj K D (t • h)) = e.symm.conj
      (diagonalAction H (fun i => exp K t ^ dx i) (fun j => exp K t ^ dy j)⁻¹) := by
  apply LinearMap.ext
  intro x
  apply e.injective
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.apply_symm_apply]
  let u := LinearMap.fst K (H × H) ((ι → K) × (κ → K)) ∘ₗ e.toLinearMap
  let v := LinearMap.snd K (H × H) ((ι → K) × (κ → K)) ∘ₗ e.toLinearMap
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have he : ∀ y, u (adj K D (t • h) y) = (0 : K) • u y := by
      intro y
      simp [u,smul_lie,hdiag]
    have hc := exp_eigen_map (adj K D (t • h)) u 0 he x
    rw [exp_zero,one_smul] at hc
    exact hc
  · funext i
    let a : Module.Dual K D := (LinearMap.proj i) ∘ₗ (LinearMap.fst K _ _ ∘ₗ v)
    have he : ∀ y, a (adj K D (t • h) y) = (dx i • t) * a y := by
      intro y
      simp [a,v,smul_lie,hdiag,nsmul_eq_mul,mul_left_comm,mul_assoc]
    have hx := exp_eigen_coord (adj K D (t • h)) a (dx i • t) he x
    rw [exp_nsmul] at hx
    simp only [diagonalAction,LinearMap.coe_mk,AddHom.coe_mk,scale_apply]
    exact hx
  · funext j
    let b : Module.Dual K D := (LinearMap.proj j) ∘ₗ (LinearMap.snd K _ _ ∘ₗ v)
    have he : ∀ y, b (adj K D (t • h) y) = -(dy j • t) * b y := by
      intro y
      simp [b,v,smul_lie,hdiag,nsmul_eq_mul,mul_left_comm,mul_assoc]
    have hy := exp_eigen_coord (adj K D (t • h)) b (-(dy j • t)) he x
    rw [exp_neg,exp_nsmul] at hy
    simp only [diagonalAction,LinearMap.coe_mk,AddHom.coe_mk,scale_apply,Pi.inv_apply]
    exact hy

/-- The nonzero parameter obtained by avoiding the polynomial determinant
roots is realized by a single exponential, over both ℝ and ℂ. -/
theorem exp_scaled (e : D ≃ₗ[K] Double H (ι → K) (κ → K)) (h : D)
    (dx : ι → ℕ) (dy : κ → ℕ)
    (hdiag : ∀ x : D, e ⁅h,x⁆ = (0, (fun i => (dx i : K) * (e x).2.1 i),
      fun j => -(dy j : K) * (e x).2.2 j)) (z : K) (hz : z ≠ 0) :
    ∃ t : K, expEnd (adj K D (t • h)) = e.symm.conj
      (diagonalAction H (fun i => (z^2) ^ dx i) (fun j => (z^2) ^ dy j)⁻¹) := by
  obtain ⟨t,ht⟩ := log_square z hz
  exact ⟨t,by rw [exp_diagonal e h dx dy hdiag t,ht]⟩

end Seaweed.Transverse
