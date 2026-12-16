import IndexOne.LieIndexTheorem
import IndexOne.Canonical

/-!
# All-index counting theorem for split realizations

The input describes the Lie algebra by a signed root basis and its
embedding in a doubled Levi algebra. No equality of indices is an input.
For an individual pair the two parts may be used independently.
-/
noncomputable section
namespace Seaweed
open Module

namespace Family
variable {K : Type} [RCLike K] {L : Type} [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L]

theorem index_lower {X : Family} {r : ℕ} {p : Pair r}
    (lo : LowerData K L (X.spans K r p.1) (X.spans K r p.2)) :
    X.index K r p ≤ Kirillov.index K L := by
  have h := lo.lower
  rw [spans_eq,spans_eq,Classical.rankIndex_eq,← index_eq] at h
  exact h

/-- Finite root data for each pair in the specified Lie realization. -/
def Split (Q : Realization K) : Prop :=
  ∀ (X : Family) (r : ℕ), X.startsAt ≤ r → ∀ p : Pair r,
    Nonempty (CascadeLimit.UpperData (Q X r p).space K X r p) ∧
    Nonempty (LowerData K (Q X r p).space (X.spans K r p.1) (X.spans K r p.2))

variable {Q : Realization K} (h : Split Q)
include h

theorem Split.tyj : TYJ Q := by
  intro X r hr p
  obtain ⟨⟨hi⟩,⟨lo⟩⟩ := h X r hr p
  exact (index_from_roots hi lo).trans (codim_inter X r p)

theorem Split.counts (X : Family) : lieNumber Q X = X.number :=
  lieNumber_eq Q h.tyj X

theorem Split.canonical :
    uniform (fun X => lieNumber Q X 0) ∧
    lieNumber Q .B = lieNumber Q .C ∧
    ∀ X : Family,
      lieNumber Q X 0 = Exec.total X ∧
      (∀ r, lieNumber Q X 0 r = X.model.H r +
        2 * ∑ i ∈ Finset.range (r+1), X.model.L i * V (r-i)) ∧
      (∀ k r, lieNumber Q X k r = if X.startsAt ≤ r then digit (X.rows r) k else 0) ∧
      ∀ r, X.startsAt ≤ r →
        (∀ p : Pair r, frobenius Q X r p ↔ Exec.test X r p = true) ∧
        (∀ k, (X.recover r).coeff k = (lieNumber Q X k r : ℚ)) := by
  simp only [h.counts]
  refine ⟨classical_unified, bc_number, fun X =>
    ⟨X.number_exec, X.number_renewal, X.all_indices, fun r hr =>
      ⟨frobenius_iff Q h.tyj X r hr, X.recover_coeff r hr⟩⟩⟩

end Family
end Seaweed
