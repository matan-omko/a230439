import IndexOne.StandardIndependentBlock
import IndexOne.StandardIndependentDim
import IndexOne.StandardCenterExact

/-!
# Commuting triples for two independent rows

A Cartan basis dual to the simple weights makes every interaction
between different nodes vanish. At one node either of the two selected
root vectors may be missing, in which case it is represented by zero.
-/
namespace Seaweed.Standard
open Module Family Matrix
noncomputable section
variable (K : Type) [Field K] [CharZero K] (X : Family) (r : ℕ)
    (hr : X.startsAt ≤ r) (p : Pair r) (ha : IndependentRow X r p.1) (hb : IndependentRow X r p.2)

include hr ha hb in
theorem independent_dimension_le :
    finrank K (algebra K X r p) ≤ Family.lieIndex (family K) X r p + 2 * Nat.card (active r p) := by
  obtain ⟨h,_,hs,hw⟩ := cartan_coordinates K X r hr
  let b := Pi.basisFun K (Fin r)
  have hC (i : Fin r) : h (b i) ∈ cartanSpan K X r := hs ▸ LinearMap.mem_range_self h _
  let H (i : Fin r) : algebra K X r p :=
    ⟨h (b i), cartanSpan_le_algebra K X r p (hC i)⟩
  let E (i : Fin r) : algebra K X r p :=
    if hi : p.1 i = false then ⟨positive K X r i, positive_mem K X r p i hi⟩ else 0
  let F (i : Fin r) : algebra K X r p :=
    if hi : p.2 i = false then ⟨(positive K X r i)ᵀ, negative_mem K X r p i hi⟩ else 0
  have cover (T : Submodule K (algebra K X r p))
      (ht : ∀ i, H i ∈ T ∧ E i ∈ T ∧ F i ∈ T) : T = ⊤ := by
    let U := T.map (algebra K X r p).toSubmodule.subtype
    have hc : cartanSpan K X r ≤ U := by
      rw [← hs,LinearMap.range_le_iff_comap,← b.span_eq]
      apply le_antisymm
      · rw [b.span_eq]; exact le_top
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact Submodule.mem_map.mpr ⟨H i,(ht i).1,rfl⟩
    have hu : (algebra K X r p).toSubmodule ≤ U := by
      rw [span_independent K X r hr p ha hb]
      apply Submodule.span_le.mpr
      rintro _ ((⟨i,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)
      · exact hc (Submodule.subset_span ⟨i,rfl⟩)
      · change p.1 i = false at hi
        exact Submodule.mem_map.mpr ⟨E i,(ht i).2.1,by simp [E,hi]; rfl⟩
      · change p.2 i = false at hi
        exact Submodule.mem_map.mpr ⟨F i,(ht i).2.2,by simp [F,hi]; rfl⟩
    apply Submodule.eq_top_iff'.mpr
    intro x
    obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp (hu x.property)
    exact (show y = x from Subtype.ext he) ▸ hy
  have hh (i j : Fin r) : ⁅H i,H j⁆ = 0 :=
    Subtype.ext (span_commute K X r _ _ (hC i) (hC j))
  have he (i j : Fin r) (hne : i ≠ j) : ⁅H i,E j⁆ = 0 := by
    unfold E
    split
    · apply Subtype.ext
      change ⁅h (b i),positive K X r j⁆ = 0
      rw [cartan_lie_positive (hC i),hw]
      simp [b,Pi.single_eq_of_ne hne.symm]
    · exact lie_zero _
  have hf (i j : Fin r) (hne : i ≠ j) : ⁅H i,F j⁆ = 0 := by
    unfold F
    split
    · apply Subtype.ext
      change ⁅h (b i),(positive K X r j)ᵀ⁆ = 0
      rw [cartan_lie_negative (hC i),hw]
      simp [b,Pi.single_eq_of_ne hne.symm]
    · exact lie_zero _
  have ee (i j : Fin r) (hne : i ≠ j) : ⁅E i,E j⁆ = 0 := by
    unfold E
    split
    · rename_i hi
      split
      · rename_i hj
        exact Subtype.ext (positive_commute K X r hr i j hne (ha i j hi hj))
      · exact lie_zero _
    · exact zero_lie _
  have ef (i j : Fin r) (hne : i ≠ j) : ⁅E i,F j⁆ = 0 := by
    unfold E F
    split
    · split
      · exact Subtype.ext (positive_negative_commute K X r hr i j hne)
      · exact lie_zero _
    · exact zero_lie _
  have ff (i j : Fin r) (hne : i ≠ j) : ⁅F i,F j⁆ = 0 := by
    unfold F
    split
    · rename_i hi
      split
      · rename_i hj
        exact Subtype.ext (negative_commute K X r hr i j hne (hb i j hi hj))
      · exact lie_zero _
    · exact zero_lie _
  let D : Kirillov.Triples K (algebra K X r p) (Fin r) := ⟨H,E,F,cover,hh,he,hf,ee,ef,ff⟩
  apply D.dimension_le (active r p)
  intro i hi
  have h₁ : p.1 i ≠ false := fun h => hi (Or.inl h)
  have h₂ : p.2 i ≠ false := fun h => hi (Or.inr h)
  exact ⟨dif_neg h₁,dif_neg h₂⟩

end
end Seaweed.Standard
