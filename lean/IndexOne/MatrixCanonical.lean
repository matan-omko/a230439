import IndexOne.MatrixTransfer
import IndexOne.BCDLower
import IndexOne.BCDUpper
import IndexOne.BCDRational
import IndexOne.BCDPattern

/-!
# From the matrix commutator to the index and the counting formulas

The root basis and the doubled Levi data are constructed for every pair.
Only the intermediate lower bound needs a normed field. Rationality of
the structure constants transfers the resulting equality to every field
of characteristic zero. We state the answer in both row conventions.
-/
noncomputable section
namespace Seaweed.Standard
open Family Module

theorem matrix_split (K : Type) [RCLike K] : Family.Split (family K) := by
  intro X r hr p
  by_cases hx : X = .A
  · subst X
    exact ⟨⟨Line.upperData K p⟩, Line.lowerData K p⟩
  exact ⟨⟨Fold.upperData K X hx hr p⟩, Fold.lowerData K X hx hr p⟩

/-- Discharge the earlier restricted interface, even though both
constructions now work independently of the outcome of the test. -/
theorem remainingData (K : Type) [RCLike K] : RemainingData K := by
  intro X r hr p _
  have h := matrix_split K X r hr p
  split
  · exact h.1
  · exact h.2

variable (K : Type) [Field K] [CharZero K]

theorem tyj : Family.TYJ (family K) := by
  intro X r hr p
  have he : lieIndex (family K) X r p = Family.index ℚ X r p := by
    by_cases hx : X = .A
    · subst X
      exact Line.lieIndex_eq K p
    rw [Fold.rational K X hx hr p, ← Fold.rational ℝ X hx hr p]
    exact Family.lie_eq (family ℝ) (matrix_split ℝ).tyj X r hr p
  exact he.trans ((Family.index_invariant K X r p).symm.trans (Family.codim_inter X r p))

/-- The first mask specifies the upper parabolic, the second the lower. -/
def standard (X : Family) (r : ℕ) (p : Pair r) : LieSubalgebra K (Mat K X r) :=
  match X with
  | .A => Line.upperParabolic K p.1 ⊓ Line.lowerParabolic K p.2
  | .B => Fold.upperParabolic K .B p.1 ⊓ Fold.lowerParabolic K .B p.2
  | .C => Fold.upperParabolic K .C p.1 ⊓ Fold.lowerParabolic K .C p.2
  | .D => Fold.upperParabolic K .D p.1 ⊓ Fold.lowerParabolic K .D p.2

variable (X : Family) (r : ℕ) (hr : X.startsAt ≤ r) (p : Pair r)
include hr in
theorem standard_eq : standard K X r p = algebra K X r p.swap := by
  cases X
  · exact Line.intersection_eq K p.1 p.2
  · exact Fold.intersection_eq K .B (by decide) hr p.1 p.2
  · exact Fold.intersection_eq K .C (by decide) hr p.1 p.2
  · exact Fold.intersection_eq K .D (by decide) hr p.1 p.2

include hr in
theorem parabolic_index : Kirillov.index K ↥(standard K X r p) = Family.index ℚ X r p := by
  rw [standard_eq K X r hr p]
  refine (Family.lie_eq _ (tyj K) X r hr p.swap).trans ?_
  simp only [Family.index, Prod.swap]
  rw [sup_comm]
  omega

include hr in
theorem matrix_index : Kirillov.index K ↥(standard K X r p) =
    (r - finrank K (X.spans K r p.1 ⊔ X.spans K r p.2 : Seaweed.Classical.RootSpan K r)) +
      finrank K (X.spans K r p.1 ⊓ X.spans K r p.2 : Seaweed.Classical.RootSpan K r) :=
  (parabolic_index K X r hr p).trans
    ((Family.index_invariant K X r p).symm.trans (Family.codim_inter X r p))

include hr in
theorem matrix_frobenius :
    (∃ f : Dual K ↥(standard K X r p), (Kirillov.form f).Nondegenerate) ↔
      Exec.test X r p = true := by
  rw [← Kirillov.index_zero_iff, parabolic_index K X r hr, Family.executable ℚ X r hr]

theorem bc_index_eq (h : 1 ≤ r) :
    Kirillov.index K ↥(standard K .B r p) = Kirillov.index K ↥(standard K .C r p) := by
  rw [parabolic_index K .B r h, parabolic_index K .C r h, Family.bc_index]

def distribution (X : Family) :=
  X.tally (fun r p => Kirillov.index K ↥(standard K X r p))

theorem counts : distribution K X = X.number := by
  funext k r
  have he : (fun p : Pair r => X.startsAt ≤ r ∧ Kirillov.index K ↥(standard K X r p) = k) =
      (fun p : Pair r => X.startsAt ≤ r ∧ Family.index ℚ X r p = k) := by
    funext p
    by_cases hr : X.startsAt ≤ r
    · rw [parabolic_index K X r hr]
    · simp [hr]
  unfold distribution number tally
  rw [he]

theorem canonical :
    uniform (fun X => distribution K X 0) ∧
    distribution K .B = distribution K .C ∧
    ∀ X : Family,
      distribution K X 0 = Exec.total X ∧
      (∀ r, distribution K X 0 r = X.model.H r +
        2 * ∑ i ∈ Finset.range (r+1), X.model.L i * V (r-i)) ∧
      (∀ k r, distribution K X k r = if X.startsAt ≤ r then digit (X.rows r) k else 0) ∧
      ∀ r, X.startsAt ≤ r →
        (∀ p : Pair r, (∃ f : Dual K ↥(standard K X r p), (Kirillov.form f).Nondegenerate) ↔
          Exec.test X r p = true) ∧
        (∀ k, (X.recover r).coeff k = (distribution K X k r : ℚ)) := by
  simp only [counts]
  exact ⟨classical_unified,bc_number,fun X =>
    ⟨X.number_exec,X.number_renewal,X.all_indices,fun r hr =>
      ⟨matrix_frobenius K X r hr,X.recover_coeff r hr⟩⟩⟩

end Seaweed.Standard
