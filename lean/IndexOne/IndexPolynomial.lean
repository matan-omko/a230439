import IndexOne.ClassicalIndex
import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation with polynomially many colors

Recover every coefficient using odd parameters 1, 3, …, 2r+1.
This avoids the exponentially large alphabet of the digit formula.
Each evaluation still sums over colorings, so no polynomial time bound
is implied.
-/
noncomputable section
namespace Seaweed.Family
open Finset Polynomial
open scoped Classical

def poly (Y : Family) (r : ℕ) : Polynomial ℚ :=
  ∑ p : Pair r, Polynomial.X ^ index ℚ Y r p

theorem index_le (Y : Family) (r : ℕ) (p : Pair r) : index ℚ Y r p ≤ r := by
  rw [index_eq]
  simpa only [Fintype.card_fin] using Cascade.idx_le ℚ (Y.rows r) p.1 p.2

theorem degree_bound (Y : Family) (r : ℕ) : (Y.poly r).degree < ↑(r+1) := by
  unfold poly
  apply lt_of_le_of_lt (b := (r : WithBot ℕ))
  · apply (Polynomial.degree_sum_le _ _).trans
    apply Finset.sup_le
    intro p _
    rw [degree_X_pow]
    exact_mod_cast Y.index_le r p
  · exact_mod_cast Nat.lt_succ_self r

theorem poly_coeff (Y : Family) (r : ℕ) (hr : Y.startsAt ≤ r) (k : ℕ) :
    (Y.poly r).coeff k = (Y.number k r : ℚ) := by
  unfold poly number tally
  rw [finset_sum_coeff, Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  simp only [coeff_X_pow, hr, true_and, eq_comm]

theorem score_eval (Y : Family) (r b : ℕ) [NeZero b] (hb : Odd b) :
    (Y.poly r).eval (b : ℚ) = (Cascade.score ℚ (Y.rows r) b : ℚ) / (b : ℚ)^r := by
  rw [Cascade.distribution ℚ (Y.rows r) hb,Fintype.card_fin]
  simp only [poly, eval_finset_sum, eval_pow, eval_X, index_eq, Nat.cast_mul,
    Nat.cast_pow,Nat.cast_sum]
  rw [mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ (by exact_mod_cast hb.pos.ne'))]

def node (i : ℕ) : ℚ := ↑(2*i+1 : ℕ)

def sample (Y : Family) (r i : ℕ) : ℚ :=
  (Cascade.score ℚ (Y.rows r) (2*i+1) : ℚ) / (node i)^r

/-- An expression using only single-row color tests at the r+1 odd nodes. -/
def recover (Y : Family) (r : ℕ) :=
  Lagrange.interpolate (range (r+1)) node (Y.sample r)

theorem interpolate (Y : Family) (r : ℕ) : Y.poly r = Y.recover r := by
  apply Lagrange.eq_interpolate_of_eval_eq
  · intro i _ j _ h
    unfold node at h
    norm_cast at h
    omega
  · rw [card_range]
    exact Y.degree_bound r
  · intro i _
    exact Y.score_eval r _ ⟨i,rfl⟩

theorem recover_coeff (Y : Family) (r : ℕ) (hr : Y.startsAt ≤ r) (k : ℕ) :
    (Y.recover r).coeff k = (Y.number k r : ℚ) := by
  rw [← Y.interpolate, Y.poly_coeff r hr]

theorem recover_A (r : ℕ) :
    (A.recover r).eval 0 = (indexOnePairs (r+1) : ℚ) := by
  rw [← coeff_zero_eq_eval_zero, recover_coeff A r (Nat.zero_le r),
    number_model]
  rfl

end Seaweed.Family
