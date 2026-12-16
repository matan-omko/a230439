import IndexOne.StandardIsolated
import IndexOne.SimpleEquality

/-!
# The Frobenius test on independent rows

The rows may select the same simple root. Such a shared selection is an
isolated matrix ideal, and its simple root belongs to both cascade spans.
If the selections are disjoint the affine index formula applies.
In type D₂ the two simple nodes are disconnected, so the conclusion holds
for every ordered pair of masks.
-/
namespace Seaweed.Standard
open Family

variable (K : Type) [RCLike K] (X : Family) (r : ℕ) (hr : X.startsAt ≤ r)
    (p : Pair r)

include hr in
theorem frobenius_iff_independent (ha : IndependentRow X r p.1) (hb : IndependentRow X r p.2) :
    Family.frobenius (family K) X r p ↔ Exec.test X r p = true := by
  by_cases h : ∀ i : Fin r, p.1 i = false → p.2 i = true
  · exact frobenius_iff_separated K X r hr p ⟨ha,hb,h⟩
  push_neg at h
  obtain ⟨i,hi,hj⟩ := h
  have hk : p.2 i = false := Bool.eq_false_iff.mpr hj
  have hn (j : Fin r) (hc : p.1 j = false ∨ p.2 j = false) : ¬ adjacent X r i j :=
    hc.elim (ha i j hi) (hb i j hk)
  refine iff_of_false (not_frobenius_isolated K X r hr p i hi hk hn) ?_
  rw [Family.executable K X r hr,Family.complementary,
    simple_span K X r hr p.1 ha,simple_span K X r hr p.2 hb]
  intro hc
  exact (simple_independent K X r hr).ne_zero i (Submodule.disjoint_def.mp hc.disjoint _
    (Submodule.subset_span ⟨i,hi,rfl⟩) (Submodule.subset_span ⟨i,hk,rfl⟩))

/-- All sixteen pairs of type D₂ masks, with no further hypotheses. -/
theorem frobenius_iff_D2 (p : Pair 2) :
    Family.frobenius (family K) .D 2 p ↔ Exec.test .D 2 p = true := by
  have h (a : Composition (2+1)) : IndependentRow .D 2 a := by
    intro i j _ _
    simp [adjacent]
    omega
  exact frobenius_iff_independent K .D 2 (by decide) p (h _) (h _)

end Seaweed.Standard
