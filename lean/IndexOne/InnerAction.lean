import IndexOne.LieTransportBase
import IndexOne.LieComm
import IndexOne.NormedLieSpace
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exponentials preserve the bracket

Transport a bilinear operation by the one-parameter flow of a derivation.
Its derivative is identically zero. This proves the preservation claim for
a single exponential, hence for any finite product, over the reals or complexes.
-/
namespace Seaweed.LieDeriv
open Module NormedSpace
noncomputable section

section Compatible
variable {K D : Type*} [RCLike K] [NormedAddCommGroup D] [NormedSpace K D]
  [FiniteDimensional K D]

private theorem deriv_exp_apply (A : D →L[K] D) (t : K) (v : D) :
    HasDerivAt (fun s : K => exp K (s • A) v) (A (exp K (t • A) v)) t := by
  letI := FiniteDimensional.complete K D
  simpa using (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t v)

private theorem deriv_transport (A : D →L[K] D) (B : D →L[K] D →L[K] D)
    (h : ∀ u v, A (B u v) = B (A u) v + B u (A v))
    (y z : D) (t : K) :
    HasDerivAt (fun s : K =>
      exp K (s • -A) (B (exp K (s • A) y) (exp K (s • A) z))) 0 t := by
  letI := FiniteDimensional.complete K D
  have hv := (B.hasFDerivAt.comp_hasDerivAt t (deriv_exp_apply A t y)).clm_apply
    (deriv_exp_apply A t z)
  have hw := (hasDerivAt_exp_smul_const (-A) t).clm_apply hv
  simpa only [Function.comp_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply,
    h, map_neg, neg_add_cancel] using hw

/-- A derivation exponentiates to a map preserving the given bilinear operation. -/
theorem expEnd_derivation (B : D →ₗ[K] End K D) (A : End K D)
    (h : ∀ u v, A (B u v) = B (A u) v + B u (A v)) (y z : D) :
    expEnd A (B y z) = B (expEnd A y) (expEnd A z) := by
  let e := End.toContinuousLinearMap (𝕜 := K) D
  let C : D →L[K] D →L[K] D := LinearMap.toContinuousLinearMap (e.toLinearMap.comp B)
  let F : K → D := fun s => exp K (s • -e A) (C (exp K (s • e A) y) (exp K (s • e A) z))
  have hv : ∀ s : K, HasDerivAt F 0 s := deriv_transport (e A) C h y z
  have he : F 0 = F 1 :=
    is_const_of_deriv_eq_zero (fun s => (hv s).differentiableAt) (fun s => (hv s).deriv) 0 1
  simp only [F, zero_smul, one_smul, exp_zero, ContinuousLinearMap.one_apply] at he
  have hh : B y z = expEnd (-A) (B (expEnd A y) (expEnd A z)) := by
    simp only [expEnd, map_neg]
    exact he
  rw [hh, ← End.mul_apply, expEnd_mul_neg, End.one_apply]

variable (ρ : D →ₗ[K] End K D)
  (hρ : ∀ x y z, ρ x (ρ y z) = ρ (ρ x y) z + ρ y (ρ x z))
include hρ

theorem expEnd_compatible (x y z : D) :
    expEnd (ρ x) (ρ y z) = ρ (expEnd (ρ x) y) (expEnd (ρ x) z) :=
  expEnd_derivation ρ (ρ x) (hρ x) y z

theorem prod_expEnd_compatible (xs : List D) (y z : D) :
    let g := (xs.map fun x => expEnd (ρ x)).prod
    g (ρ y z) = ρ (g y) (g z) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [List.map_cons, List.prod_cons, End.mul_apply, ih, expEnd_compatible ρ hρ]
    rfl

end Compatible

section Adjoint
variable (K : Type*) [RCLike K] {D : Type*} [NormedLieRing D] [NormedLieSpace K D]
    [FiniteDimensional K D]

/-- The adjoint exponential preserves the Lie bracket. -/
theorem expEnd_adj_lie (x y z : D) :
    expEnd (adj K D x) ⁅y,z⁆ = ⁅expEnd (adj K D x) y, expEnd (adj K D x) z⁆ :=
  expEnd_compatible (adj K D) (fun a b c => leibniz_lie a b c) x y z

/-- A product of adjoint exponentials acts by Lie homomorphisms. -/
theorem prod_expEnd_adj_lie (xs : List D) (y z : D) :
    let g := (xs.map fun x => expEnd (adj K D x)).prod
    g ⁅y,z⁆ = ⁅g y, g z⁆ :=
  prod_expEnd_compatible (adj K D) (fun a b c => leibniz_lie a b c) xs y z

/-- The intertwining identity used by the left/right differentiation swap. -/
theorem prod_expEnd_adj_intertwine (xs : List D) (y : D) :
    let g := (xs.map fun x => expEnd (adj K D x)).prod
    adj K D (g y) * g = g * adj K D y := by
  apply LinearMap.ext
  intro z
  exact (prod_expEnd_adj_lie K xs y z).symm

end Adjoint
end
end Seaweed.LieDeriv
