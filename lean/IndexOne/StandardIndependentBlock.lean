import IndexOne.Kirillov
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# A rank bound for a Lie algebra spanned by commuting triples

Only brackets across different triples must vanish. The bracket of two
members of a triple may lie outside its span. Every functional restricts
to an alternating three-by-three block, contributing at most two to
the rank. A triple with both root vectors zero contributes nothing.
-/
namespace Seaweed.Kirillov
open Module LinearMap
noncomputable section
variable {K L I : Type} [Field K] [LieRing L] [LieAlgebra K L]

private theorem two_of_three (u v w : Dual K L) (a b c : K)
    (hs : a • u + b • v + c • w = 0) (hz : a = 0 → b = 0 → c = 0 → u = 0) :
    ∃ x y : Dual K L, ∀ T : Submodule K (Dual K L), x ∈ T → y ∈ T →
      u ∈ T ∧ v ∈ T ∧ w ∈ T := by
  by_cases hc : c = 0
  · rw [hc, zero_smul,add_zero] at hs
    by_cases hb : b = 0
    · refine ⟨v,w,fun T hv hw => ⟨?_,hv,hw⟩⟩
      by_cases ha : a = 0
      · rw [hz ha hb hc]; exact T.zero_mem
      rw [hb,zero_smul,add_zero] at hs
      exact (T.smul_mem_iff ha).mp (by rw [hs]; exact T.zero_mem)
    · refine ⟨u,w,fun T hu hw => ⟨hu,(T.smul_mem_iff hb).mp ?_,hw⟩⟩
      rw [eq_neg_of_add_eq_zero_right hs]
      exact T.neg_mem (T.smul_mem a hu)
  · refine ⟨u,v,fun T hu hv => ⟨hu,hv,(T.smul_mem_iff hc).mp ?_⟩⟩
    rw [eq_neg_of_add_eq_zero_right hs]
    exact T.neg_mem (T.add_mem (T.smul_mem a hu) (T.smul_mem b hv))

/-- Generators indexed by nodes. A missing root vector is represented by zero. -/
structure Triples (K L I : Type) [Field K] [LieRing L] [LieAlgebra K L] where
  h : I → L
  e : I → L
  f : I → L
  cover : ∀ T : Submodule K L, (∀ i, h i ∈ T ∧ e i ∈ T ∧ f i ∈ T) → T = ⊤
  hh : ∀ i j, ⁅h i,h j⁆ = 0
  he : ∀ i j, i ≠ j → ⁅h i,e j⁆ = 0
  hf : ∀ i j, i ≠ j → ⁅h i,f j⁆ = 0
  ee : ∀ i j, i ≠ j → ⁅e i,e j⁆ = 0
  ef : ∀ i j, i ≠ j → ⁅e i,f j⁆ = 0
  ff : ∀ i j, i ≠ j → ⁅f i,f j⁆ = 0

namespace Triples
variable (D : Triples K L I) (φ : Dual K L)

private theorem test_zero (ψ : Dual K L) (hz : ∀ i, ψ (D.h i) = 0 ∧ ψ (D.e i) = 0 ∧ ψ (D.f i) = 0) :
    ψ = 0 := LinearMap.ker_eq_top.mp (D.cover (ker ψ) hz)

private theorem relation (i : I) :
    φ ⁅D.e i,D.f i⁆ • form φ (D.h i) + φ ⁅D.f i,D.h i⁆ • form φ (D.e i) +
      φ ⁅D.h i,D.e i⁆ • form φ (D.f i) = 0 := by
  apply D.test_zero
  intro j
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,form_apply]
  by_cases hij : i = j
  · subst j
    rw [← lie_skew (D.e i) (D.h i),← lie_skew (D.h i) (D.f i),← lie_skew (D.f i) (D.e i)]
    simp only [lie_self,map_zero,map_neg]
    constructor
    · ring
    constructor <;> ring
  · rw [D.hh,D.he i j hij,D.hf i j hij,D.ee i j hij,D.ef i j hij,D.ff i j hij,
      ← lie_skew (D.e i) (D.h j),D.he j i (Ne.symm hij),
      ← lie_skew (D.f i) (D.h j),D.hf j i (Ne.symm hij),
      ← lie_skew (D.f i) (D.e j),D.ef j i (Ne.symm hij)]
    simp

private theorem vanishing (i : I) (he : φ ⁅D.h i,D.e i⁆ = 0) (hf : φ ⁅D.f i,D.h i⁆ = 0) :
    form φ (D.h i) = 0 := by
  apply D.test_zero
  intro j
  simp only [form_apply,D.hh,map_zero,true_and]
  by_cases hij : i = j
  · subst j
    exact ⟨he, by rw [← lie_skew,map_neg,hf,neg_zero]⟩
  · rw [D.he i j hij,D.hf i j hij,map_zero]; trivial

theorem rank_le [Finite I] [FiniteDimensional K L] (s : Set I)
    (ho : ∀ i ∉ s, D.e i = 0 ∧ D.f i = 0) :
    finrank K (LinearMap.range (form φ)) ≤ 2 * Nat.card s := by
  classical
  letI : Fintype s := Fintype.ofFinite s
  have ht (i : s) := two_of_three _ _ _ _ _ _ (D.relation φ i)
    (fun _ hf he => D.vanishing φ i he hf)
  choose x y hxy using ht
  let T := Submodule.span K (Set.range x)
  let U := Submodule.span K (Set.range y)
  have hle : LinearMap.range (form φ) ≤ T ⊔ U := by
    apply LinearMap.range_le_iff_comap.mpr
    apply D.cover
    intro i
    by_cases hi : i ∈ s
    · let j : s := ⟨i,hi⟩
      exact hxy j (T ⊔ U) (le_sup_left (a := T) (b := U) (Submodule.subset_span ⟨j,rfl⟩))
        (le_sup_right (a := T) (b := U) (Submodule.subset_span ⟨j,rfl⟩))
    · obtain ⟨he,hf⟩ := ho i hi
      have hh := D.vanishing φ i (by simp [he]) (by simp [hf])
      simp [Submodule.mem_comap,he,hf,hh]
  have h₁ : finrank K T ≤ Nat.card s := by
    rw [Nat.card_eq_fintype_card]
    exact finrank_range_le_card x
  have h₂ : finrank K U ≤ Nat.card s := by
    rw [Nat.card_eq_fintype_card]
    exact finrank_range_le_card y
  have hs := Submodule.finrank_sup_add_finrank_inf_eq T U
  rw [two_mul]
  exact (Submodule.finrank_mono hle).trans
    ((Nat.le_add_right _ _).trans (hs.le.trans (Nat.add_le_add h₁ h₂)))

theorem dimension_le [Finite I] [FiniteDimensional K L] (s : Set I)
    (ho : ∀ i ∉ s, D.e i = 0 ∧ D.f i = 0) :
    finrank K L ≤ index K L + 2 * Nat.card s := by
  obtain ⟨φ,hφ⟩ := index_attained K L
  rw [← hφ,stabilizer,← (form φ).finrank_range_add_finrank_ker]
  have h := D.rank_le φ s ho
  omega

end Triples
end
end Seaweed.Kirillov
