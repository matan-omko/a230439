import IndexOne.Unified
import IndexOne.CJoint
import IndexOne.DRoot
import IndexOne.BCRank

/-!
# Counting arbitrary pairs of omitted-root sets

The tests on the inputs are independent of the split and terminal decoder.
At rank zero A includes the empty pair. B/C start at 1 and D starts at 2.
-/
noncomputable section
namespace Seaweed
open Filter
open scoped Topology

theorem RootBits.test_equiv (n : ℕ) (p : TypeB.Pair n) :
    RootBits.Test n p ↔ TypeB.Test n p := by
  rw [RootBits.test_iff]
  have hj : Cert.CJointLaw := by
    intro u v j
    exact JR.C_joint j
  dsimp only [TypeB.Test, RootBits.Good]
  rw [Cert.rawC_iff Cert.c_complete hj]

theorem RootBits.ordered_eq_B (n : ℕ) : RootBits.ordered n = TypeB.ordered n := by
  have he : RootBits.Test n = TypeB.Test n :=
    funext fun p => propext (RootBits.test_equiv n p)
  rw [RootBits.ordered,he]
  rfl

namespace Family

/-- Use simple root indicators, with true meaning omitted. -/
abbrev Pair (r : ℕ) := TypeB.Pair r

def test (X : Family) (r : ℕ) (p : Pair r) : Prop :=
  match X with
  | A => IndexOne (n := r+1) p.1 p.2
  | B | C => RootBits.Test r p
  | D => TypeD.RootTest r p

def rootCount (X : Family) (r : ℕ) : ℕ :=
  Nat.card {p : Pair r // X.test r p}

theorem roots_eq (X : Family) : X.rootCount = X.model.ordered := by
  funext r
  cases X with
  | A => rfl
  | B => exact RootBits.ordered_eq_B r
  | C => exact (RootBits.ordered_eq_B r).trans (TypeB.equal_C r)
  | D => exact TypeD.rootPairs_eq r

theorem bc_iff (r : ℕ) (p : Pair r) : B.test r p ↔ C.test r p := Iff.rfl

theorem root_renewal (X : Family) (r : ℕ) :
    X.rootCount r = X.model.H r + 2 * ∑ i ∈ Finset.range (r+1), X.model.L i * V (r-i) := by
  rw [X.roots_eq,X.model.renewal]

def hasPole (a : ℕ → ℕ) (c ρ R : ℝ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h {z | ‖z‖ < R} ∧
    (∀ z : ℂ, ‖z‖ < ρ →
      HasSum (fun n : ℕ => (a n : ℂ) * z^n) (h z + (c : ℂ) / (1 - z / ρ))) ∧
    (∃ hm : MeromorphicAt (fun z => h z + (c : ℂ) / (1 - z / ρ)) (ρ : ℂ),
      hm.order = ((-1 : ℤ) : WithTop ℤ))

open Boundary in
def uniform (N : Family → ℕ → ℕ) : Prop :=
    ∃ ρ : ℝ, IsRoot ρ ∧ (∀ x, IsRoot x → x = ρ) ∧ 87/50 < ρ⁻¹ ∧
    ∃ θ B₀ R : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ B₀ ∧ ρ < R ∧ ∀ X : Family,
      (series (N X) = series X.model.H +
        2 * series X.model.L * series E * (1 - series M)⁻¹) ∧
      hasPole (N X) (X.model.constant ρ) ρ R ∧
      0 < X.model.constant ρ ∧
      (∀ r : ℕ, |(N X r : ℝ) * ρ^r - X.model.constant ρ| ≤ B₀ * θ^r) ∧
      Tendsto (fun r : ℕ => (N X r : ℝ)^((r : ℝ)⁻¹)) atTop (𝓝 ρ⁻¹) ∧
      Tendsto (fun r : ℕ => (N X (r+1) : ℝ) / N X r) atTop (𝓝 ρ⁻¹) ∧
      (∀ Y : Family, Tendsto (fun r : ℕ => (N X r : ℝ) / N Y r)
         atTop (𝓝 (X.model.mass ρ / Y.model.mass ρ)))

/-- One common rank theorem on the original two indicator rows. -/
theorem roots_unified : uniform rootCount := by
  rw [show rootCount = (fun X => X.model.ordered) from funext roots_eq]
  exact unified

theorem root_comparison (X Y : Family) :
    Boundary.series Y.model.L * (Boundary.series X.rootCount - Boundary.series X.model.H) =
    Boundary.series X.model.L * (Boundary.series Y.rootCount - Boundary.series Y.model.H) := by
  rw [X.roots_eq,Y.roots_eq]
  exact X.model.comparison Y.model

end Family
end Seaweed
