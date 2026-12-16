import IndexOne.StandardSymmetric
import IndexOne.StandardSimple
import IndexOne.StandardCenterWeights

/-!
# A nonzero adjoint-stable ideal obstructs the Frobenius condition

A matrix Lie algebra over the real or complex numbers cannot be Frobenius
if it contains a nonzero ideal stable under conjugate transpose. In the
standard realization this applies when both signs of one simple root are
present and no adjacent root is active.
-/

namespace Seaweed.Standard
open Module Family Matrix LieSubalgebra

section Ideal

variable {K n : Type} [RCLike K] [Fintype n] [DecidableEq n]

/-- Restrict a functional to the ideal. Its trace representative gives a
stabilizer vector for the whole algebra. If the restriction is zero the
entire ideal lies in the stabilizer. -/
theorem not_frobenius_of_adjoint_ideal (q t : LieSubalgebra K (Matrix n n K))
    (ht : t ≤ q) (hi : ∀ a ∈ q, ∀ b ∈ t, ⁅a,b⁆ ∈ t)
    (hc : ∀ a ∈ t, aᴴ ∈ t) (hn : ∃ a : t, a ≠ 0) :
    ¬ ∃ f : Dual K q, (Kirillov.form f).Nondegenerate := by
  rintro ⟨f,hf⟩
  let j : t →ₗ[K] q := t.toSubmodule.subtype.codRestrict q.toSubmodule fun a => ht a.property
  obtain ⟨z,hz⟩ := ((tracePair t).toDual (tracePair_nondegenerate t hc)).surjective (f.comp j)
  change tracePair t z = f.comp j at hz
  have evalB (v : t) (a : q) :
      f ⁅j v,a⁆ = trace (z.val * (v.val * a.val - a.val * v.val)) := by
    have hv : ⁅v.val,a.val⁆ ∈ t := by
      rw [← lie_skew]
      exact t.neg_mem (hi _ a.property _ v.property)
    exact (LinearMap.congr_fun hz ⟨_,hv⟩).symm
  have hz0 : z = 0 := by
    have hj : j z = 0 := by
      apply hf
      intro a
      rw [Kirillov.form_apply,evalB,mul_sub,trace_sub,trace_mul_cycle' z.val a.val z.val,sub_self]
    exact Subtype.ext (congrArg (fun x : q => x.val) hj)
  obtain ⟨v,hv⟩ := hn
  have hj : j v = 0 := by
    apply hf
    intro a
    rw [Kirillov.form_apply,evalB,hz0]
    change trace ((0 : Matrix n n K) * _) = 0
    rw [zero_mul,Matrix.trace_zero]
  exact hv (Subtype.ext (congrArg (fun x : q => x.val) hj))

end Ideal

section Generation
variable {K D : Type} [Field K] [LieRing D] [LieAlgebra K D]

/-- Testing the normalizer on generators of both Lie spans suffices. -/
theorem normalizes_lieSpan {s u : Set D}
    (h : ∀ a ∈ s, ∀ b ∈ u, ⁅a,b⁆ ∈ lieSpan K D u) :
    ∀ a ∈ lieSpan K D s, ∀ b ∈ lieSpan K D u, ⁅a,b⁆ ∈ lieSpan K D u := by
  let t := lieSpan K D u
  intro a ha
  induction ha using LieSubalgebra.lieSpan_induction with
  | mem a ha =>
    intro b hb
    induction hb using LieSubalgebra.lieSpan_induction with
    | mem b hb => exact h a ha b hb
    | zero => rw [lie_zero]; exact t.zero_mem
    | add _ _ _ _ hx hy => rw [lie_add]; exact t.add_mem hx hy
    | smul c _ _ hx => rw [lie_smul]; exact t.smul_mem c hx
    | lie x y hx hy ihx ihy =>
      rw [leibniz_lie]
      exact t.add_mem (t.lie_mem ihx hy) (t.lie_mem hx ihy)
  | zero => intro b _; rw [zero_lie]; exact t.zero_mem
  | add _ _ _ _ hx hy => intro b hb; rw [add_lie]; exact t.add_mem (hx b hb) (hy b hb)
  | smul c _ _ hx => intro b hb; rw [smul_lie]; exact t.smul_mem c (hx b hb)
  | lie x y _ _ hx hy =>
    intro b hb
    rw [← sub_eq_of_eq_add (leibniz_lie x y b)]
    exact t.sub_mem (hx _ (hy b hb)) (hy _ (hx b hb))

end Generation

section Simple
variable (K : Type) [RCLike K] (X : Family) (r : ℕ) (hr : X.startsAt ≤ r)
    (p : Pair r) (i : Fin r)

private theorem adjoint_root_span (a : Mat K X r)
    (ha : a ∈ lieSpan K _ {positive K X r i,(positive K X r i)ᵀ}) :
    aᴴ ∈ lieSpan K _ {positive K X r i,(positive K X r i)ᵀ} := by
  let t := lieSpan K _ {positive K X r i,(positive K X r i)ᵀ}
  induction ha using LieSubalgebra.lieSpan_induction with
  | mem a ha =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    apply LieSubalgebra.subset_lieSpan
    rcases ha with rfl|rfl
    · rw [positive_adjoint]; simp
    · rw [← positive_adjoint,conjTranspose_conjTranspose]; simp
  | zero => rw [conjTranspose_zero]; exact t.zero_mem
  | add a b _ _ ha hb => rw [conjTranspose_add]; exact t.add_mem ha hb
  | smul c a _ ha => rw [conjTranspose_smul]; exact t.smul_mem _ ha
  | lie a b _ _ ha hb =>
    rw [Ring.lie_def,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul]
    exact t.lie_mem hb ha

include hr in
theorem not_frobenius_isolated (hp : p.1 i = false) (hn : p.2 i = false)
    (h : ∀ j : Fin r, p.1 j = false ∨ p.2 j = false → ¬ adjacent X r i j) :
    ¬ Family.frobenius (family K) X r p := by
  let t := lieSpan K _ {positive K X r i,(positive K X r i)ᵀ}
  have he : positive K X r i ∈ t := LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)
  have hf : (positive K X r i)ᵀ ∈ t := LieSubalgebra.subset_lieSpan (by simp)
  refine not_frobenius_of_adjoint_ideal (algebra K X r p) t ?_ ?_ (adjoint_root_span K X r i)
    ⟨⟨_,he⟩,fun heq => positive_ne_zero K X r hr i (congrArg Subtype.val heq)⟩
  · apply LieSubalgebra.lieSpan_le.mpr
    exact Set.insert_subset (positive_mem K X r p i hp)
      (Set.singleton_subset_iff.mpr (negative_mem K X r p i hn))
  · apply normalizes_lieSpan
    intro a ha b hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    have hb' : b ∈ t := by rcases hb with rfl|rfl <;> assumption
    rcases ha with ((⟨j,rfl⟩|⟨j,hj,rfl⟩)|⟨j,hj,rfl⟩)
    · have hd : diagonal K X r j ∈ cartanSpan K X r := Submodule.subset_span ⟨j,rfl⟩
      rcases hb with rfl|rfl
      · rw [cartan_lie_positive hd]; exact t.smul_mem _ he
      · rw [cartan_lie_negative hd]; exact t.smul_mem _ hf
    · by_cases e : j = i
      · subst j; exact t.lie_mem he hb'
      have na := (adjacent_symm X r j i).not.mpr (h j (.inl hj))
      rcases hb with rfl|rfl
      · rw [positive_commute K X r hr j i e na]; exact t.zero_mem
      · rw [positive_negative_commute K X r hr j i e]; exact t.zero_mem
    · by_cases e : j = i
      · subst j; exact t.lie_mem hf hb'
      have na := (adjacent_symm X r j i).not.mpr (h j (.inr hj))
      change ⁅(positive K X r j)ᵀ,b⁆ ∈ t
      rcases hb with rfl|rfl
      · rw [← lie_skew,positive_negative_commute K X r hr i j (Ne.symm e),neg_zero]; exact t.zero_mem
      · rw [negative_commute K X r hr j i e na]; exact t.zero_mem

end Simple
end Seaweed.Standard
