import IndexOne.SimpleBasis
import IndexOne.StandardSimple
import IndexOne.StandardCoroot

/-!
# Linear span for independent rows

A bracket of distinct roots on one side vanishes, as does a mixed
bracket at distinct nodes. At a shared node the mixed bracket is in
the diagonal Cartan. Thus generating the Lie algebra adds no directions
beyond the original vector span.
-/

namespace Seaweed.Standard
open Family Module Matrix

variable (K : Type) [Field K] (X : Family) (r : ℕ) (hr : X.startsAt ≤ r)
    (p : Pair r) (ha : IndependentRow X r p.1) (hb : IndependentRow X r p.2)

include hr ha hb

private theorem bracket_mem_span {a b : Mat K X r} (hx : a ∈ generators K X r p)
    (hy : b ∈ generators K X r p) : ⁅a,b⁆ ∈ Submodule.span K (generators K X r p) := by
  let S := Submodule.span K (generators K X r p)
  have hd (i : Fin r) : diagonal K X r i ∈ cartanSpan K X r :=
    Submodule.subset_span ⟨i,rfl⟩
  have he : cartanSpan K X r ≤ S :=
    Submodule.span_mono (fun _ h => Or.inl (Or.inl h))
  have hp (i : Fin r) (hi : p.1 i = false) : positive K X r i ∈ S :=
    Submodule.subset_span (Or.inl (Or.inr ⟨i,hi,rfl⟩))
  have hn (i : Fin r) (hi : p.2 i = false) : (positive K X r i)ᵀ ∈ S :=
    Submodule.subset_span (Or.inr ⟨i,hi,rfl⟩)
  have hm (i j : Fin r) : ⁅positive K X r i,(positive K X r j)ᵀ⁆ ∈ S := by
    by_cases hij : i = j
    · subst j
      exact he (coroot_mem K X r hr i)
    · rw [positive_negative_commute K X r hr i j hij]
      exact S.zero_mem
  rcases hx with ((⟨i,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩) <;>
    rcases hy with ((⟨j,rfl⟩|⟨j,hj,rfl⟩)|⟨j,hj,rfl⟩)
  · rw [diagonal_commute]
    exact S.zero_mem
  · rw [cartan_lie_positive (hd i)]
    exact S.smul_mem _ (hp j hj)
  · rw [cartan_lie_negative (hd i)]
    exact S.smul_mem _ (hn j hj)
  · rw [← lie_skew, cartan_lie_positive (hd j)]
    exact S.neg_mem (S.smul_mem _ (hp i hi))
  · by_cases e : i = j
    · subst j; rw [lie_self]; exact S.zero_mem
    · rw [positive_commute K X r hr i j e (ha i j hi hj)]
      exact S.zero_mem
  · exact hm i j
  · rw [← lie_skew, cartan_lie_negative (hd j)]
    exact S.neg_mem (S.smul_mem _ (hn i hi))
  · rw [← lie_skew]
    exact S.neg_mem (hm j i)
  · by_cases e : i = j
    · subst j; rw [lie_self]; exact S.zero_mem
    · rw [negative_commute K X r hr i j e (hb i j hi hj)]
      exact S.zero_mem

theorem span_independent :
    (algebra K X r p).toSubmodule = Submodule.span K (generators K X r p) := by
  let S := Submodule.span K (generators K X r p)
  have closed {x y : Mat K X r} (hx : x ∈ S) (hy : y ∈ S) : ⁅x,y⁆ ∈ S := by
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem _ _ hx hy => exact bracket_mem_span K X r hr p ha hb hx hy
    | zero_left => rw [zero_lie]; exact S.zero_mem
    | zero_right => rw [lie_zero]; exact S.zero_mem
    | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_lie]; exact S.add_mem h₁ h₂
    | add_right _ _ _ _ _ _ h₁ h₂ => rw [lie_add]; exact S.add_mem h₁ h₂
    | smul_left _ _ _ _ _ h => rw [smul_lie]; exact S.smul_mem _ h
    | smul_right _ _ _ _ _ h => rw [lie_smul]; exact S.smul_mem _ h
  let T : LieSubalgebra K (Mat K X r) := { toSubmodule := S, lie_mem' := closed }
  apply le_antisymm _ LieSubalgebra.submodule_span_le_lieSpan
  suffices algebra K X r p ≤ T from this
  exact LieSubalgebra.lieSpan_le.mpr (fun _ h => Submodule.subset_span h)

theorem dim_independent_le :
    finrank K (algebra K X r p) ≤ r + Fintype.card {i : Fin r // p.1 i = false} +
      Fintype.card {i : Fin r // p.2 i = false} := by
  let pos := positive K X r ∘ (Subtype.val : {i : Fin r // p.1 i = false} → Fin r)
  let neg := (fun i => (positive K X r i)ᵀ) ∘ (Subtype.val : {i : Fin r // p.2 i = false} → Fin r)
  let gen := Sum.elim (Sum.elim (diagonal K X r) pos) neg
  have he : Set.range gen = generators K X r p := by
    simp only [gen, Set.Sum.elim_range, pos, neg, Set.range_comp, Subtype.range_val_subtype]
    rfl
  change finrank K (algebra K X r p).toSubmodule ≤ _
  rw [span_independent K X r hr p ha hb, ← he]
  simpa only [Fintype.card_sum, Fintype.card_fin] using finrank_range_le_card (R := K) gen

end Seaweed.Standard
