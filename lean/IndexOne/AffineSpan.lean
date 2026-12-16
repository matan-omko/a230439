import IndexOne.AffineIndex
import Mathlib.Algebra.Lie.Subalgebra

/-!
# Index of the Lie span of independent affine directions

The weight vectors need only be nonzero. Acting with a single coordinate
isolates its vector and proves linear independence. The same bracket
identities ensure that the linear span is already closed under brackets.
-/

namespace Seaweed.Kirillov
open Module LinearMap LieSubalgebra

variable {K D ι S : Type*} [Field K] [LieRing D] [LieAlgebra K D] [Fintype S]
    (h : (ι → K) →ₗ[K] D) (x : S → D) (a : S ↪ ι)
    (hact : ∀ u s, ⁅h u,x s⁆ = u (a s) • x s)
    (hh : ∀ u v, ⁅h u,h v⁆ = 0)
    (xx : ∀ s t, ⁅x s,x t⁆ = 0)

include hact in
theorem affine_independent (hx : ∀ s, x s ≠ 0) : LinearIndependent K x := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc s
  let u : ι → K := fun i => if i = a s then 1 else 0
  have he : ⁅h u,∑ j, c j • x j⁆ = 0 := by rw [hc,lie_zero]
  rw [lie_sum,Finset.sum_eq_single s] at he
  · simp only [lie_smul,hact,u,if_true,one_smul] at he
    exact (smul_eq_zero.mp he).resolve_right (hx s)
  · intro j _ hj
    rw [lie_smul,hact,show u (a j) = 0 from if_neg (show a j ≠ a s from fun e => hj (a.injective e)),zero_smul,smul_zero]
  · simp

include hact hh xx in
theorem affine_lieSpan_split (z : D)
    (hz : z ∈ lieSpan K D (Set.range h ∪ Set.range x)) :
    ∃ (u : ι → K) (c : S → K), h u + ∑ s, c s • x s = z := by
  classical
  induction hz using LieSubalgebra.lieSpan_induction with
  | mem z hz =>
    rcases hz with (⟨u,rfl⟩|⟨s,rfl⟩)
    · exact ⟨u,0,by simp⟩
    · exact ⟨0,fun j => if j = s then 1 else 0,by simp [ite_smul]⟩
  | zero => exact ⟨0,0,by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨u,c,rfl⟩ := ha
    obtain ⟨v,d,rfl⟩ := hb
    exact ⟨u+v,c+d,by simp only [map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib,
      add_add_add_comm (h u) (h v)]⟩
  | smul k _ _ ha =>
    obtain ⟨u,c,rfl⟩ := ha
    exact ⟨k • u,k • c,by simp only [map_smul,Pi.smul_apply,smul_add,Finset.smul_sum,
      smul_smul,smul_eq_mul]⟩
  | lie _ _ _ _ ha hb =>
    obtain ⟨u,c,rfl⟩ := ha
    obtain ⟨v,d,rfl⟩ := hb
    have hxv (s : S) : ⁅x s,h v⁆ = -(v (a s) • x s) := by rw [← lie_skew,hact]
    refine ⟨0,fun s => d s * u (a s) - c s * v (a s),?_⟩
    simp only [map_zero,zero_add,add_lie,lie_add,hh,lie_sum,sum_lie,lie_smul,smul_lie,
      hact,hxv,xx,smul_zero,smul_neg,smul_smul,Finset.sum_const_zero,add_zero,sub_smul,
      Finset.sum_sub_distrib,Finset.sum_neg_distrib,sub_eq_add_neg,add_smul,neg_smul,Finset.sum_add_distrib]
    rw [add_comm]

/-- No separate dimension, span or linear independence certificates are needed. -/
theorem index_affine_span [Fintype ι] [FiniteDimensional K D]
    (h : (ι → K) →ₗ[K] D) (x : S → D) (a : S ↪ ι)
    (hi : Function.Injective h) (hx : ∀ s, x s ≠ 0)
    (hact : ∀ u s, ⁅h u,x s⁆ = u (a s) • x s)
    (hh : ∀ u v, ⁅h u,h v⁆ = 0)
    (xx : ∀ s t, ⁅x s,x t⁆ = 0) :
    index K ↥(lieSpan K D (Set.range h ∪ Set.range x)) = Fintype.card ι - Fintype.card S := by
  let q := lieSpan K D (Set.range h ∪ Set.range x)
  let H : (ι → K) →ₗ[K] q := h.codRestrict q.toSubmodule fun u =>
    LieSubalgebra.subset_lieSpan (s := Set.range h ∪ Set.range x) (Or.inl ⟨u,rfl⟩)
  let X : S → q := fun s => ⟨x s,LieSubalgebra.subset_lieSpan
    (s := Set.range h ∪ Set.range x) (Or.inr ⟨s,rfl⟩)⟩
  have act : ∀ u s, ⁅H u,X s⁆ = u (a s) • X s := fun u s => Subtype.ext (hact u s)
  have indep := affine_independent H X a act (fun s e => hx s (congrArg Subtype.val e))
  refine index_affine H X a (fun _ _ he => hi (congrArg Subtype.val he)) indep ?_ act
    (fun u v => Subtype.ext (hh u v)) (fun s t => Subtype.ext (xx s t))
  apply Submodule.eq_top_iff'.mpr
  intro z
  obtain ⟨u,c,he⟩ := affine_lieSpan_split h x a hact hh xx z.val z.property
  refine Submodule.mem_sup.mpr ⟨H u,⟨u,rfl⟩,∑ s, c s • X s,
    (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨c,rfl⟩,?_⟩
  apply Subtype.ext
  change q.toSubmodule.subtype (H u + ∑ s, c s • X s) = _
  rw [map_add,map_sum]
  simp only [map_smul]
  exact he

end Seaweed.Kirillov
