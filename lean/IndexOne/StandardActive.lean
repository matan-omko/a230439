import IndexOne.SimpleBasis
import IndexOne.StandardCenterCoordinates

/-!
# Inputs with no root selected on both sides

Use one signed root vector for each active node. Reorient the corresponding
Cartan coordinate when the node occurs in the second row.
-/
noncomputable section
namespace Seaweed.Standard
open Module Family Matrix LieSubalgebra
variable (K : Type) [Field K] {X : Family} {r : ℕ} {p : Pair r}

def orient (p : Pair r) : (Fin r → K) ≃ₗ[K] (Fin r → K) where
  toFun u i := if p.1 i then -u i else u i
  invFun u i := if p.1 i then -u i else u i
  left_inv u := by funext i; cases h : p.1 i <;> simp [h]
  right_inv u := by funext i; cases h : p.1 i <;> simp [h]
  map_add' u v := by funext i; cases h : p.1 i <;> simp [h,add_comm]
  map_smul' c u := by funext i; cases h : p.1 i <;> simp [h]

def chosen (X : Family) (r : ℕ) (p : Pair r) (s : active r p) : Mat K X r :=
  if p.1 s.val then (positive K X r s)ᵀ else positive K X r s

theorem other_bit (s : active r p) (hs : p.1 s.val = true) : p.2 s.val = false :=
  s.property.resolve_left (by simp [hs])

theorem chosen_action (s : active r p)
    (h : (Fin r → K) →ₗ[K] Mat K X r) (hr : LinearMap.range h = cartanSpan K X r)
    (hw : ∀ u i, weight K X r i (h u) = u i) (u : Fin r → K) :
    ⁅h (orient K p u),chosen K X r p s⁆ = u s • chosen K X r p s := by
  have hM : h (orient K p u) ∈ cartanSpan K X r :=
    hr ▸ LinearMap.mem_range_self h _
  unfold chosen
  split
  · rename_i hs
    rw [cartan_lie_negative hM,hw]
    simp [orient,hs]
  · rename_i hs
    rw [cartan_lie_positive hM,hw]
    simp [orient,hs]

theorem span_active (sep : Separated X r p)
    (h : (Fin r → K) →ₗ[K] Mat K X r) (hr : LinearMap.range h = cartanSpan K X r) :
    algebra K X r p = lieSpan K _
      (Set.range (h.comp (orient K p).toLinearMap) ∪ Set.range (chosen K X r p)) := by
  have he : Set.range (h.comp (orient K p).toLinearMap) = (cartanSpan K X r : Set _) := by
    rw [← hr]
    exact (orient K p).surjective.range_comp h
  rw [he]
  apply le_antisymm
  · apply lieSpan_le.mpr
    rintro _ ((⟨i,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)
    · exact subset_lieSpan (Or.inl (Submodule.subset_span ⟨i,rfl⟩))
    · change p.1 i = false at hi
      apply subset_lieSpan
      exact Or.inr ⟨⟨i,Or.inl hi⟩, by simp [chosen, hi]⟩
    · change p.2 i = false at hi
      have hs : p.1 i = true := by
        cases hs : p.1 i with
        | true => rfl
        | false => exact absurd (sep.2.2 i hs) (by simp [hi])
      apply subset_lieSpan
      exact Or.inr ⟨⟨i,Or.inr hi⟩,by simp [chosen,hs]⟩
  · apply lieSpan_le.mpr
    rintro m (hm|⟨s,rfl⟩)
    · have hle : cartanSpan K X r ≤ (algebra K X r p).toSubmodule :=
        Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact diagonal_mem K X r p i)
      exact hle hm
    · unfold chosen
      cases he : p.1 s.val with
      | false => exact positive_mem K X r p _ he
      | true => exact negative_mem K X r p _ (other_bit s he)

end Seaweed.Standard
