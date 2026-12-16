import IndexOne.StandardCenter
import IndexOne.StandardCenterCoordinates
import IndexOne.StandardSimplePos
import IndexOne.SimpleBasis

/-!
# Dimension of the central part of the Cartan

The shared-omission lower bound is exact for diagonal elements in
characteristic zero. A central diagonal is determined by its weights
at just the omitted nodes.
-/

namespace Seaweed.Standard
open Family Module LinearMap Matrix

theorem inactive_eq_shared (r : ℕ) (p : Pair r) :
    r - Nat.card (active r p) = shared r p := by
  have he : active r p = {i | ¬ (p.1 i = true ∧ p.2 i = true)} := by
    ext i
    change (p.1 i = false ∨ p.2 i = false) ↔ ¬ (p.1 i = true ∧ p.2 i = true)
    cases p.1 i <;> cases p.2 i <;> decide
  rw [he]
  change r - Nat.card {i : Fin r // ¬ (p.1 i = true ∧ p.2 i = true)} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin, shared]
  have h := Fintype.card_subtype_le (fun i : Fin r => p.1 i = true ∧ p.2 i = true)
  rw [Fintype.card_fin] at h
  omega

variable (K : Type) [Field K] [CharZero K] (X : Family) (r : ℕ) (p : Pair r)

theorem centralDiagonals_dim (hr : X.startsAt ≤ r) :
    finrank K (centralDiagonals K X r p) = shared r p := by
  apply le_antisymm _ (shared_le_center K X r p)
  let T := {i : Fin r // p.1 i = true ∧ p.2 i = true}
  let incl : centralDiagonals K X r p →ₗ[K] Mat K X r :=
    { toFun := fun a => a.val.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φ : centralDiagonals K X r p →ₗ[K] (T → K) :=
    LinearMap.pi fun i => (weight K X r i.val).comp incl
  have hinj : Function.Injective φ := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro a ha
    refine Subtype.ext (Subtype.ext (cartan_zero_of_weights hr a.property.1 ?_))
    intro i
    by_cases h₁ : p.1 i = false
    · have hc : ⁅a.val.val, positive K X r i⁆ = 0 :=
        congrArg Subtype.val (a.property.2 ⟨_,positive_mem K X r p i h₁⟩)
      rw [cartan_lie_positive a.property.1] at hc
      exact (smul_eq_zero.mp hc).resolve_right (positive_ne_zero K X r hr i)
    by_cases h₂ : p.2 i = false
    · have hc : ⁅a.val.val, (positive K X r i)ᵀ⁆ = 0 :=
        congrArg Subtype.val (a.property.2 ⟨_,negative_mem K X r p i h₂⟩)
      rw [cartan_lie_negative a.property.1, neg_smul, neg_eq_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right
        (fun he => positive_ne_zero K X r hr i (by simpa using congrArg Matrix.transpose he))
    exact congrFun ha ⟨i,by simpa using h₁,by simpa using h₂⟩
  have he := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi] at he
  exact he

end Seaweed.Standard
