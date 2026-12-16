import IndexOne.LieMinorsBase
import IndexOne.LieDeriv

/-!
# Stability of the minor span under the two infinitesimal actions

The left action needs only an invariant output subspace. The right action
needs only an invariant input subspace. They need not be equal.
-/

namespace Seaweed.LieDeriv
open Module
variable {K D : Type*} [Field K] [Infinite K] [AddCommGroup D] [Module K D]
  (ρ : D →ₗ[K] End K D) (q U : Submodule K D) (k : ℕ) (x : D)

/-- The left action precomposes one dual with ρ x, preserving its vanishing
on U whenever ρ x maps U into itself. -/
theorem L_mem (hx : ∀ y ∈ U, ρ x y ∈ U) (f : poly K D) (hf : f ∈ minors q U k) :
    L ρ x f ∈ minors q U k := by
  suffices hs : minors q U k ≤ (minors q U k).comap (Llin ρ x) from hs hf
  apply Submodule.span_le.mpr
  rintro _ ⟨u, ℓ, hu, hl, rfl⟩
  change L ρ x (minor u ℓ) ∈ minors q U k
  rw [deriv_minor_left _ _ (L_var ρ x)]
  refine (minors q U k).sum_mem fun i _ => minor_mem q U u _ hu ?_
  intro j y hy
  by_cases he : j = i
  · subst j
    rw [Function.update_self]
    exact hl i _ (hx y hy)
  · rw [Function.update_of_ne he]
    exact hl j _ hy

/-- The right action applies ρ x to one input, preserving membership in q
whenever ρ x maps q into itself. -/
theorem R_mem (hx : ∀ y ∈ q, ρ x y ∈ q) (f : poly K D) (hf : f ∈ minors q U k) :
    R ρ x f ∈ minors q U k := by
  suffices hs : minors q U k ≤ (minors q U k).comap (Rlin ρ x) from hs hf
  apply Submodule.span_le.mpr
  rintro _ ⟨u, ℓ, hu, hl, rfl⟩
  change R ρ x (minor u ℓ) ∈ minors q U k
  rw [deriv_minor_right _ _ (R_var ρ x)]
  refine (minors q U k).sum_mem fun i _ => minor_mem q U _ ℓ ?_ hl
  intro j
  by_cases he : j = i
  · subst j
    rw [Function.update_self]
    exact hx _ (hu i)
  · rw [Function.update_of_ne he]
    exact hu j

end Seaweed.LieDeriv
