import IndexOne.ClassicalIndex
import IndexOne.Kirillov

/-!
# A precise interface to the classical Lie index theorem

For an abstract realization the index formula is a hypothesis. MatrixCanonical
proves it for all four standard matrix families. The transfer theorem
uses the minimum over all coadjoint stabilizers of a genuine Lie algebra.
Neither the count from cascade roots nor its asymptotics needs this input.
-/

noncomputable section
namespace Seaweed
open Module

/-- A finite-dimensional Lie algebra attached to one input. -/
structure LieData (K : Type) [Field K] where
  space : Type
  instRing : LieRing space
  instAlg : LieAlgebra K space
  instFin : FiniteDimensional K space

attribute [instance] LieData.instRing LieData.instAlg LieData.instFin

namespace Family
variable {K : Type} [Field K]

/-- The algebra at an absent low rank can be arbitrary. It contributes no pairs. -/
abbrev Realization (K : Type) [Field K] :=
  Family → (r : ℕ) → Pair r → LieData K

variable (Q : Realization K)

def lieIndex (X : Family) (r : ℕ) (p : Pair r) :=
  Kirillov.index K (Q X r p).space

def lieNumber (X : Family) := X.tally (lieIndex Q X)

def frobenius (X : Family) (r : ℕ) (p : Pair r) :=
  ∃ f : Dual K (Q X r p).space, (Kirillov.form f).Nondegenerate

/-- Index formula in codimension-plus-intersection form. The statement
must be established for the chosen family of actual standard seaweeds. -/
def TYJ : Prop :=
  ∀ (X : Family) (r : ℕ), X.startsAt ≤ r → ∀ p : Pair r,
    let U := spans K X r p.1
    let V := spans K X r p.2
    lieIndex Q X r p =
      (r - finrank K (U ⊔ V : Classical.RootSpan K r)) +
        finrank K (U ⊓ V : Classical.RootSpan K r)

variable [NeZero (2 : K)]

theorem codim_inter (X : Family) (r : ℕ) (p : Pair r) :
    index K X r p =
      (r - finrank K (spans K X r p.1 ⊔ spans K X r p.2 : Classical.RootSpan K r)) +
        finrank K (spans K X r p.1 ⊓ spans K X r p.2 : Classical.RootSpan K r) := by
  rw [index_eq, spans_eq K, spans_eq K, Cascade.idx_eq, Fintype.card_fin,
    Cascade.jointRank, Cascade.rk, Cascade.span_union]

theorem lie_eq (h : TYJ Q) (X : Family) (r : ℕ) (hr : X.startsAt ≤ r) (p : Pair r) :
    lieIndex Q X r p = index ℚ X r p :=
  (h X r hr p).trans ((codim_inter X r p (K := K)).symm.trans (index_invariant K X r p))

theorem frobenius_iff (h : TYJ Q) (X : Family) (r : ℕ) (hr : X.startsAt ≤ r) (p : Pair r) :
    frobenius Q X r p ↔ Exec.test X r p = true := by
  rw [frobenius, ← Kirillov.index_zero_iff, executable ℚ X r hr, ← lie_eq Q h X r hr]
  rfl

theorem lieNumber_eq (h : TYJ Q) (X : Family) : lieNumber Q X = X.number := by
  funext k r
  have he : (fun p : Pair r => X.startsAt ≤ r ∧ lieIndex Q X r p = k) =
      (fun p : Pair r => X.startsAt ≤ r ∧ index ℚ X r p = k) := by
    funext p
    by_cases hr : X.startsAt ≤ r
    · rw [lie_eq Q h X r hr]
    · simp [hr]
  unfold lieNumber number tally
  rw [he]

/-- Both conclusions from the same standard input, with every index counted. -/
theorem lie_transfer (h : TYJ Q) :
    uniform (fun X => lieNumber Q X 0) ∧
    ∀ (X : Family) (k r : ℕ),
      lieNumber Q X k r = if X.startsAt ≤ r then digit (X.rows r) k else 0 := by
  simp only [lieNumber_eq Q h]
  exact ⟨classical_unified,all_indices⟩

end Family
end Seaweed
