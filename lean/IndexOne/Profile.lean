import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-!
# A single-row calculation for pairs with complementary constraints

For each row a we have a cost d a and a finite set K a of obstructions.
At target cost r, a pair is accepted exactly when its two sets are disjoint.
For cascades the cost is the number of roots and the obstructions are
nonzero simultaneous orthogonal vectors. The interpretation of a cascade
for the four split matrix families is proved in MatrixCanonical.
-/
namespace Seaweed.Profile
open Finset PowerSeries
open scoped Classical
noncomputable section

variable {A W : Type} [Fintype A] [Fintype W]
variable (K : A → Finset W) (d : A → ℕ)

def P (s : Finset W) : PowerSeries ℤ :=
  ∑ a : A, if s ⊆ K a then X ^ d a else 0

def pairs (r : ℕ) : ℕ :=
  ((univ : Finset (A × A)).filter (fun p =>
    r = d p.1 + d p.2 ∧ Disjoint (K p.1) (K p.2))).card

omit [Fintype A] in
private theorem indicator (a b : A) :
    (if Disjoint (K a) (K b) then (1 : PowerSeries ℤ) else 0) =
      ∑ s ∈ (univ : Finset W).powerset, (-1 : PowerSeries ℤ) ^ s.card *
        ((if s ⊆ K a then 1 else 0) * (if s ⊆ K b then 1 else 0)) := by
  let f : W → PowerSeries ℤ := fun w => if w ∈ K a ∧ w ∈ K b then -1 else 0
  trans ∏ w : W, (1 + f w)
  · by_cases h : Disjoint (K a) (K b)
    · rw [if_pos h]
      exact (prod_eq_one fun w _ => by simp [f]; exact fun hw => disjoint_left.mp h hw).symm
    · rw [if_neg h]
      rw [disjoint_left] at h
      push_neg at h
      obtain ⟨w,ha,hb⟩ := h
      exact (prod_eq_zero (mem_univ w) (by simp [f, ha, hb])).symm
  rw [prod_one_add]
  apply sum_congr rfl
  intro s _
  by_cases ha : s ⊆ K a
  · by_cases hb : s ⊆ K b
    · rw [if_pos ha, if_pos hb, mul_one, mul_one, ← prod_const]
      exact prod_congr rfl (fun w hw => if_pos ⟨ha hw,hb hw⟩)
    · rw [if_neg hb, mul_zero, mul_zero]
      obtain ⟨w,hw,h⟩ := not_subset.mp hb
      exact prod_eq_zero hw (by simp [f,h])
  · rw [if_neg ha, zero_mul, mul_zero]
    obtain ⟨w,hw,h⟩ := not_subset.mp ha
    exact prod_eq_zero hw (by simp [f,h])

theorem series :
    (∑ p : A × A, (if Disjoint (K p.1) (K p.2) then (1 : PowerSeries ℤ) else 0) *
       X ^ (d p.1 + d p.2)) =
    ∑ s ∈ (univ : Finset W).powerset, (-1 : PowerSeries ℤ) ^ s.card * P K d s ^ 2 := by
  simp_rw [indicator, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type, P, pow_two, sum_mul, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases ha : s ⊆ K a <;> by_cases hb : s ⊆ K b <;> simp [ha,hb,pow_add]

/-- One-row generating functions recover all ordered-pair counts. -/
theorem squares (r : ℕ) :
    (pairs K d r : ℤ) = coeff ℤ r
      (∑ s ∈ (univ : Finset W).powerset, (-1 : PowerSeries ℤ) ^ s.card * P K d s ^ 2) := by
  rw [← series, map_sum, pairs, ← sum_boole]
  apply sum_congr rfl
  intro p _
  by_cases h : Disjoint (K p.1) (K p.2) <;> simp [h, coeff_X_pow]

end
end Seaweed.Profile
