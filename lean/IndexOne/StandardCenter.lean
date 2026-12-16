import IndexOne.StandardCenterWeights

/-!
# Shared omissions force a central subspace

Restrict the simple weights to the roots present on at least one side.
Their common kernel in the diagonal Cartan commutes with every generator
and hence with the entire Lie span. The argument applies over any field.
-/

noncomputable section
namespace Seaweed.Standard
open Family Module LinearMap

variable (K : Type) [Field K] (X : Family) (r : ℕ) (p : Pair r)

/-- Number of simple roots omitted on both sides. -/
def shared (p : Pair r) : ℕ := Fintype.card {i : Fin r // p.1 i = true ∧ p.2 i = true}

/-- Test one linear weight per root appearing on at least one side. -/
def activeWeights : cartanSpan K X r →ₗ[K] ({i : Fin r // ¬ (p.1 i = true ∧ p.2 i = true)} → K) :=
  LinearMap.pi fun i => (weight K X r i.val).comp (cartanSpan K X r).subtype

theorem ker_activeWeights_dim : shared r p ≤ finrank K (ker (activeWeights K X r p)) := by
  have he := (activeWeights K X r p).finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le (range (activeWeights K X r p))
  rw [finrank_pi, Fintype.card_subtype_compl, Fintype.card_fin] at hr
  have hle := Fintype.card_subtype_le (fun i : Fin r => p.1 i = true ∧ p.2 i = true)
  rw [Fintype.card_fin] at hle
  rw [show finrank K (cartanSpan K X r) = r from diagonal_dim K X r] at he
  unfold shared
  omega

theorem cartanSpan_le_algebra : cartanSpan K X r ≤ (algebra K X r p).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact diagonal_mem K X r p i

theorem central_of_activeWeights {a : cartanSpan K X r}
    (ha : a ∈ ker (activeWeights K X r p)) {b : Mat K X r} (hb : b ∈ algebra K X r p) :
    ⁅a.val,b⁆ = 0 := by
  have hw (i : Fin r) (hi : ¬ (p.1 i = true ∧ p.2 i = true)) :
      weight K X r i a.val = 0 := congrFun (mem_ker.mp ha) ⟨i,hi⟩
  induction hb using LieSubalgebra.lieSpan_induction K with
  | mem _ h =>
    rcases h with ((⟨i,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩)
    · exact span_commute K X r _ _ a.property (Submodule.subset_span (Set.mem_range_self i))
    · change p.1 i = false at hi
      rw [cartan_lie_positive a.property, hw i (by simp [hi]), zero_smul]
    · change p.2 i = false at hi
      rw [cartan_lie_negative a.property, hw i (by simp [hi]), neg_zero, zero_smul]
  | zero => rw [lie_zero]
  | add _ _ _ _ h₁ h₂ => rw [lie_add, h₁, h₂, add_zero]
  | smul _ _ _ h => rw [lie_smul, h, smul_zero]
  | lie _ _ _ _ h₁ h₂ => rw [leibniz_lie, h₁, h₂, zero_lie, lie_zero, add_zero]

/-- The subspace of central diagonal elements inside the matrix algebra. -/
def centralDiagonals : Submodule K (algebra K X r p) where
  carrier := {a | a.val ∈ cartanSpan K X r ∧ ∀ b : algebra K X r p, ⁅a,b⁆ = 0}
  zero_mem' := ⟨(cartanSpan K X r).zero_mem, fun _ => zero_lie _⟩
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨(cartanSpan K X r).add_mem ha hb, fun c => by rw [add_lie, ha', hb', add_zero]⟩
  smul_mem' := by
    rintro c a ⟨ha,ha'⟩
    exact ⟨(cartanSpan K X r).smul_mem c ha, fun b => by rw [smul_lie, ha', smul_zero]⟩

theorem shared_le_center : shared r p ≤ finrank K (centralDiagonals K X r p) := by
  let f : ker (activeWeights K X r p) →ₗ[K] centralDiagonals K X r p :=
    { toFun := fun a =>
        ⟨⟨a.val.val, cartanSpan_le_algebra K X r p a.val.property⟩,
          a.val.property, fun b => Subtype.ext (central_of_activeWeights K X r p a.property b.property)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : centralDiagonals K X r p => z.val.val) h))
  exact (ker_activeWeights_dim K X r p).trans (LinearMap.finrank_le_finrank_of_injective hf)

theorem center_le_index : finrank K (centralDiagonals K X r p) ≤
    Family.lieIndex (family K) X r p := by
  rw [index_realization]
  obtain ⟨f,hf⟩ := Kirillov.index_attained K (algebra K X r p)
  rw [← hf]
  apply Submodule.finrank_mono
  intro a ha
  exact Kirillov.mem_stabilizer.mpr fun b => by rw [ha.2 b, map_zero]

theorem shared_le_index : shared r p ≤ Family.lieIndex (family K) X r p :=
  (shared_le_center K X r p).trans (center_le_index K X r p)

variable {r p} {j : Fin r} (h₁ : p.1 j = true) (h₂ : p.2 j = true)
include h₁ h₂

theorem central_of_shared :
    ∃ a : algebra K X r p, a ≠ 0 ∧ a.val ∈ cartanSpan K X r ∧ ∀ b : algebra K X r p, ⁅a,b⁆ = 0 := by
  have hp : 0 < shared r p := Fintype.card_pos_iff.mpr ⟨⟨j,h₁,h₂⟩⟩
  have hn := hp.trans_le (shared_le_center K X r p)
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.mpr hn.ne')
  exact ⟨a,hne,ha⟩

theorem not_frobenius_of_shared : ¬ Family.frobenius (family K) X r p := by
  change ¬ ∃ f : Dual K (algebra K X r p), (Kirillov.form f).Nondegenerate
  rw [← Kirillov.index_zero_iff, ← index_realization]
  have hp : 0 < shared r p := Fintype.card_pos_iff.mpr ⟨⟨j,h₁,h₂⟩⟩
  exact (hp.trans_le (shared_le_index K X r p)).ne'

end Seaweed.Standard
