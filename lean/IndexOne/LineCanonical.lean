import IndexOne.LineTheorem
import IndexOne.LinePattern

/-!
# The conventional ordered pair of block parabolics

The first row in the intersection specifies the negative root spaces.
This is the opposite of the order in the matrix generator list.
The index is unchanged upon exchanging the two masks.
-/
noncomputable section
namespace Seaweed.Standard.Line
open Family Module
variable (K : Type) [Field K] [CharZero K] {r : ℕ}

def intersection (a b : Row r) : LieSubalgebra K (Mat K .A r) :=
  upperParabolic K a ⊓ lowerParabolic K b

def standardIndex (r : ℕ) (p : Pair r) :=
  Kirillov.index K ↥(intersection K (r := r) p.1 p.2)

/-- The true index of the parabolic intersection in the specified row order. -/
theorem parabolic_index (a b : Row r) :
    standardIndex K r (a,b) = Family.index ℚ .A r (a,b) := by
  change Kirillov.index K ↥(upperParabolic K a ⊓ lowerParabolic K b) = _
  rw [intersection_eq]
  refine (lieIndex_eq K (r := r) (b,a)).trans ?_
  simp only [Family.index]
  rw [sup_comm]
  omega

/-- The direct equivalence between a Lie property and a single cycle. -/
theorem parabolic_orbit (a b : Row r) :
    (∃ f : Dual K ↥(upperParabolic K a ⊓ lowerParabolic K b),
      (Kirillov.form f).Nondegenerate) ↔ IndexOne (n := r+1) a b := by
  rw [← Kirillov.index_zero_iff]
  change standardIndex K r (a,b) = 0 ↔ _
  rw [parabolic_index]
  exact Family.rank_test ℚ .A r (Nat.zero_le _) (a,b)

def distributionAt (k r : ℕ) := Nat.card {p : Pair r // standardIndex K r p = k}

theorem standard_counts : distributionAt K = lieNumber (family K) .A := by
  rw [counts]
  funext k r
  have h : standardIndex K r = Family.index ℚ .A r :=
    funext fun p => parabolic_index K p.1 p.2
  unfold distributionAt number tally
  simp only [h,show Family.A.startsAt ≤ r from Nat.zero_le _, true_and]

/-- All ranks, including the zero algebra at n = 1. -/
theorem canonical :
    (∀ r (a b : Row r), (∃ f : Dual K ↥(upperParabolic K a ⊓ lowerParabolic K b),
      (Kirillov.form f).Nondegenerate) ↔ IndexOne (n := r+1) a b) ∧
    (∀ r, distributionAt K 0 r = indexOnePairs (r+1)) ∧
    (∀ k r, distributionAt K k r = digit (Family.A.rows r) k ∧
      (Family.A.recover r).coeff k = (distributionAt K k r : ℚ)) ∧
    (∀ r, distributionAt K 0 r = G r + 2 * ∑ i ∈ Finset.range (r+1), E i * Seaweed.V (r-i)) := by
  rw [standard_counts]
  exact ⟨fun _ a b => parabolic_orbit K a b,a230439 K,distribution K,
    fun r => (a230439 K r).trans (TypeA.renewal r)⟩

end Seaweed.Standard.Line
