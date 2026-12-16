import IndexOne.IndexPolynomial
import IndexOne.CascadeBases
import IndexOne.WeylDefect
import IndexOne.LieTransfer

/-!
# One classical rank theorem

The index here is the explicit expression in coordinate-root spans.
The bridge to actual coadjoint stabilizers for standard matrix
seaweeds is proved in MatrixCanonical. All low-rank conventions are part of the statements.
-/
noncomputable section
namespace Seaweed.Family
open Module

/-- A common geometric interpretation by two reflections. The pairing
chosen for this dimension identity need not be Weyl invariant. -/
theorem reflection_defect (X : Family) (r : ℕ) (p : Pair r) :
    finrank ℚ (LinearMap.ker (Weyl.rootReflection (spans ℚ X r p.1) -
      Weyl.rootReflection (spans ℚ X r p.2))) = index ℚ X r p := by
  rw [Weyl.defect_roots, index_eq, spans_eq, spans_eq, Classical.rankIndex_eq]

/-- An executable criterion, two coefficient formulas, exact renewal
and dominant-pole asymptotics for the same four rank sequences. -/
theorem canonical :
    uniform (fun X => X.number 0) ∧
    B.number = C.number ∧
    ∀ X : Family,
      X.number 0 = Exec.total X ∧
      (∀ r, X.number 0 r = X.model.H r +
        2 * ∑ i ∈ Finset.range (r+1), X.model.L i * V (r-i)) ∧
      (∀ k r, X.number k r = if X.startsAt ≤ r then digit (X.rows r) k else 0) ∧
      ∀ r, X.startsAt ≤ r →
        (∀ p : Pair r, Exec.test X r p = true ↔ index ℚ X r p = 0) ∧
        (∀ k, (X.recover r).coeff k = (X.number k r : ℚ)) :=
  ⟨classical_unified, bc_number, fun X =>
    ⟨X.number_exec, X.number_renewal, X.all_indices, fun r hr =>
      ⟨executable ℚ X r hr, X.recover_coeff r hr⟩⟩⟩

end Seaweed.Family
