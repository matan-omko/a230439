import IndexOne.LieDerivBase
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Exponential curves in a finite-dimensional endomorphism algebra

Transfer the Banach-algebra exponential to the algebraic endomorphism
space. Only linear coordinates of a curve need to be differentiated,
so no topology on the polynomial algebra is required.
-/

noncomputable section
namespace Seaweed.LieDeriv
open Module NormedSpace

variable {K D : Type*} [RCLike K] [NormedAddCommGroup D] [NormedSpace K D]
    [FiniteDimensional K D]

/-- Exponential of an algebraic endomorphism, using the operator norm. -/
def expEnd (A : End K D) : End K D :=
  (End.toContinuousLinearMap (𝕜 := K) D).symm
    (exp K (End.toContinuousLinearMap D A))

@[simp] theorem expEnd_zero : expEnd (0 : End K D) = 1 := by
  rw [expEnd, map_zero, exp_zero, map_one]

theorem expEnd_add {A B : End K D} (h : Commute A B) :
    expEnd (A + B) = expEnd A * expEnd B := by
  letI := FiniteDimensional.complete K D
  unfold expEnd
  rw [map_add, exp_add_of_commute (h.map (End.toContinuousLinearMap D)), map_mul]

@[simp] theorem expEnd_neg_mul (A : End K D) : expEnd (-A) * expEnd A = 1 := by
  rw [← expEnd_add (Commute.refl A).neg_left,neg_add_cancel,expEnd_zero]

@[simp] theorem expEnd_mul_neg (A : End K D) : expEnd A * expEnd (-A) = 1 := by
  rw [← expEnd_add (Commute.refl A).neg_right,add_neg_cancel,expEnd_zero]

/-- A linear functional expressed on continuous endomorphisms. -/
private def coord (ℓ : Dual K (End K D)) : (D →L[K] D) →L[K] K :=
  LinearMap.toContinuousLinearMap
    (ℓ.comp (End.toContinuousLinearMap (𝕜 := K) D).symm.toLinearMap)

theorem analyticAt_expEnd_mul (A g : End K D) (ℓ : Dual K (End K D)) (t : K) :
    AnalyticAt K (fun s : K => ℓ (expEnd (s • A) * g)) t := by
  letI := FiniteDimensional.complete K D
  let e := End.toContinuousLinearMap (𝕜 := K) D
  have ha : AnalyticAt K (fun s : K => s • e A) t :=
    analyticAt_id.smul (analyticAt_const (v := e A))
  have hb : AnalyticAt K (fun s : K => exp K (s • e A) * e g) t :=
    ((exp_analytic _).comp ha).mul analyticAt_const
  simp only [expEnd,map_smul]
  exact ((coord ℓ).analyticAt _).comp hb

theorem hasDerivAt_expEnd_mul (A g : End K D) (ℓ : Dual K (End K D)) (t : K) :
    HasDerivAt (fun s : K => ℓ (expEnd (s • A) * g))
      (ℓ (A * (expEnd (t • A) * g))) t := by
  letI := FiniteDimensional.complete K D
  let e := End.toContinuousLinearMap (𝕜 := K) D
  have h := (hasDerivAt_exp_smul_const' (e A) t).mul_const (e g)
  rw [mul_assoc] at h
  simp only [expEnd,map_smul]
  exact (coord ℓ).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_expEnd_zero (A : End K D) (d : D) (φ : Dual K D) :
    HasDerivAt (fun t : K => φ (expEnd (t • A) d)) (φ (A d)) 0 := by
  let atD : End K D →ₗ[K] D :=
    { toFun := fun A => A d, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let ℓ : Dual K (End K D) := φ.comp atD
  have h := hasDerivAt_expEnd_mul A 1 ℓ 0
  simp only [zero_smul,expEnd_zero,mul_one] at h
  exact h

/-- The one-dimensional identity principle in the form needed for transport. -/
theorem analytic_zero {f : K → K} (hf : AnalyticOnNhd K f Set.univ)
    (hz : ∀ n : ℕ, iteratedDeriv n f 0 = 0) (t : K) : f t = 0 := by
  have hs := (hf 0 (Set.mem_univ _)).hasFPowerSeriesAt
  have he : HasFPowerSeriesAt f (0 : FormalMultilinearSeries K K K) 0 := by
    convert hs
    ext n x
    simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff,hz]
  exact congrFun (hf.eq_of_eventuallyEq (analyticOnNhd_const (v := 0))
    he.eventually_eq_zero) t

end Seaweed.LieDeriv
