import IndexOne.LineCanonical
import IndexOne.IndependentTheorem
import IndexOne.SplitTransfer
import IndexOne.StandardIndependent
import IndexOne.StandardOne
import IndexOne.SharedReject

/-!
# A restricted interface for the standard matrix realization

MatrixCanonical proves RemainingData and the full formula for every pair.

The zero-index count needs just one side of the index formula on a
restricted class of pairs. On accepted pairs the signed root basis
suffices. On rejected pairs a doubled Levi embedding suffices.
The independent-row, symmetric and shared-omission cases are direct.
-/
noncomputable section
namespace Seaweed.Standard
open Family
variable (K : Type) [RCLike K] (X : Family) (r : ℕ) (hr : X.startsAt ≤ r) (p : Pair r)

/-- A pair outside the direct arguments. A selected node has bit false. -/
def Residual (X : Family) (r : ℕ) (p : Pair r) : Prop :=
  X ≠ .A ∧ 2 ≤ r ∧ ¬ (X = .D ∧ r = 2) ∧
  (¬ ∃ i : Fin r, p.1 i = true ∧ p.2 i = true) ∧ p.1 ≠ p.2 ∧
  ¬ (IndependentRow X r p.1 ∧ IndependentRow X r p.2)

include hr in
theorem direct_test (hd : ¬ Residual X r p) :
    Family.frobenius (family K) X r p ↔ Exec.test X r p = true := by
  by_cases hx : X = .A
  · subst X
    exact Line.frobenius_iff K p
  by_cases hs : ∃ i : Fin r, p.1 i = true ∧ p.2 i = true
  · exact frobenius_iff_shared K X r p hs
  by_cases hi : IndependentRow X r p.1 ∧ IndependentRow X r p.2
  · exact frobenius_iff_independent K X r hr p hi.1 hi.2
  by_cases hl : 2 ≤ r
  · by_cases ht : X = .D ∧ r = 2
    · obtain ⟨rfl,rfl⟩ := ht
      exact frobenius_iff_D2 K p
    · have he : p.1 = p.2 := by
        by_contra hn
        exact hd ⟨hx,hl,ht,hs,hn,hi⟩
      exact frobenius_iff_equal K X r p (by omega) hr he
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · exact (hi ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩).elim
  rw [Family.frobenius,← Kirillov.index_zero_iff,Family.executable K X 1 hr,
      ← lieIndex_one K X hr]
  rfl

/-- These are construction obligations, with no reference to a Lie index. -/
def RemainingData : Prop :=
  ∀ (X : Family) (r : ℕ), X.startsAt ≤ r → ∀ p : Pair r, Residual X r p →
    if Exec.test X r p then
      Nonempty (CascadeLimit.UpperData ↥(algebra K X r p) K X r p)
    else
      Nonempty (LowerData K ↥(algebra K X r p) (X.spans K r p.1) (X.spans K r p.2))

variable {K} (h : RemainingData K)
include hr h in
theorem matrix_test :
    Family.frobenius (family K) X r p ↔ Exec.test X r p = true := by
  by_cases hd : Residual X r p
  · have data := h X r hr p hd
    rw [Family.frobenius,← Kirillov.index_zero_iff]
    change Kirillov.index K ↥(algebra K X r p) = 0 ↔ _
    have he := Family.executable K X r hr p
    cases ht : Exec.test X r p with
    | true =>
      rw [if_pos ht] at data
      obtain ⟨hi⟩ := data
      exact iff_of_true (Nat.eq_zero_of_le_zero (hi.upper.trans_eq (he.mp ht))) rfl
    | false =>
      rw [if_neg (by simp [ht])] at data
      obtain ⟨lo⟩ := data
      refine iff_of_false (fun hz => ?_) (by decide)
      have heq := he.mpr (Nat.eq_zero_of_le_zero ((Family.index_lower lo).trans_eq hz))
      simp [ht] at heq
  exact direct_test K X r hr p hd

include h in
theorem matrix_zero : lieNumber (family K) X 0 = X.rootCount := by
  apply X.tally_zero
  intro r hr p
  rw [lieIndex,Kirillov.index_zero_iff]
  exact (matrix_test X r hr p h).trans (Exec.test_iff X r p)

include h in
theorem matrix_unified : uniform (fun X => lieNumber (family K) X 0) := by
  rw [show (fun X => lieNumber (family K) X 0) = rootCount from
    funext fun X => matrix_zero X h]
  exact roots_unified

end Seaweed.Standard
