import IndexOne.Check
import IndexOne.Base
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-! # The cut-word formula is block reversal

At a cut, reversal is the disjoint union of the two smaller reversals.
On a cut-free block it is i ↦ length - i in zero-based numbering.
In particular each odd-sized block has exactly one fixed point.
-/
namespace Seaweed

open Finset

def flipAt (w : Word) (b : Bool) (i : Fin (w.length + 1)) : Fin (w.length + 1) :=
  ⟨revAt b w i.val, Nat.lt_succ_of_le (revAt_le b w (Nat.le_of_lt_succ i.isLt))⟩

variable {w : Word} {b : Bool} {i : ℕ}

private theorem run_cut (u v : Word) (b : Bool) :
    run b (u ++ some b :: v) = run b u := by
  induction u with
  | nil => simp [run]
  | cons a t ih => simp [run, ih]

theorem revAt_cut_left (u v : Word) (b : Bool) (hi : i ≤ u.length) :
    revAt b (u ++ some b :: v) i = revAt b u i := by
  unfold revAt
  rw [List.take_append_of_le_length hi, List.drop_append_of_le_length hi, run_cut]

theorem revAt_cut_right (u v : Word) (b : Bool) (i : ℕ) :
    revAt b (u ++ some b :: v) (u.length + 1 + i) = u.length + 1 + revAt b v i := by
  unfold revAt
  have hl := run_le b (v.take i).reverse
  rw [List.length_reverse, List.length_take] at hl
  rw [show u.length + 1 + i = u.length + (i + 1) by omega, List.take_append, List.drop_append]
  simp only [List.take_succ_cons, List.drop_succ_cons, List.reverse_append, List.reverse_cons,
    List.append_assoc, List.singleton_append, run_cut]
  omega

private theorem run_full (h : some b ∉ w) : run b w = w.length := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at h
    simp [run, Ne.symm h.1, ih h.2]

theorem revAt_full (h : some b ∉ w) (hi : i ≤ w.length) : revAt b w i = w.length - i := by
  have hl : some b ∉ (w.take i).reverse := by
    simpa using (fun hm => h (List.mem_of_mem_take (i := i) hm))
  have hr : some b ∉ w.drop i := fun hm => h (List.mem_of_mem_drop hm)
  simp [revAt, run_full hl, run_full hr, min_eq_left hi]

private theorem row_induction {P : Word → Prop} (b : Bool)
    (base : ∀ w, some b ∉ w → P w)
    (step : ∀ u v : Word, P u → P v → P (u ++ some b :: v)) (w : Word) : P w := by
  by_cases h : some b ∈ w
  · obtain ⟨u, v, rfl⟩ := List.append_of_mem h
    exact step u v (row_induction b base step u) (row_induction b base step v)
  · exact base w h
termination_by w.length
decreasing_by all_goals subst_vars; simp <;> omega

theorem revAt_involutive (w : Word) (b : Bool) :
    ∀ i, i ≤ w.length → revAt b w (revAt b w i) = i := by
  induction w using row_induction b with
  | base w h =>
    intro i hi
    rw [revAt_full h hi, revAt_full h (Nat.sub_le _ _), Nat.sub_sub_self hi]
  | step u v hu hv =>
    intro i hi
    by_cases h : i ≤ u.length
    · rw [revAt_cut_left u v b h, revAt_cut_left u v b (revAt_le b u h), hu i h]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show u.length + 1 ≤ i by omega)
      rw [List.length_append, List.length_cons] at hi
      rw [revAt_cut_right, revAt_cut_right, hv j (by omega)]

theorem flip_involutive (w : Word) (b : Bool) : Function.Involutive (flipAt w b) := by
  intro i
  exact Fin.ext (revAt_involutive w b i.val (Nat.le_of_lt_succ i.isLt))

private theorem oddRow_cut (u v : Word) (b p : Bool) :
    oddRow b p (u ++ some b :: v) = oddRow b p u + oddRow b true v := by
  induction u generalizing p with
  | nil => simp [oddRow]
  | cons a t ih =>
    simp only [List.cons_append, oddRow, ih, Nat.add_assoc]
    split <;> omega

private theorem oddRow_full (h : some b ∉ w) (p : Bool) :
    oddRow b p w = (w.length + (if p then 1 else 0)) % 2 := by
  induction w generalizing p with
  | nil => cases p <;> rfl
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at h
    cases p <;> simp [oddRow, Ne.symm h.1, ih h.2]
    omega

private def fixed (w : Word) (b : Bool) :=
  ∑ i ∈ range (w.length + 1), if revAt b w i = i then 1 else 0

private theorem fixed_full (h : some b ∉ w) : fixed w b = oddRow b true w := by
  unfold fixed
  rw [sum_eq_single_of_mem (w.length / 2) (mem_range.mpr (by omega))]
  · rw [oddRow_full h true, revAt_full h (by omega)]
    simp only [if_true]
    split <;> omega
  · intro i hi hn
    rw [mem_range] at hi
    rw [revAt_full h (by omega), if_neg (by omega)]

private theorem fixed_cut (u v : Word) (b : Bool) :
    fixed (u ++ some b :: v) b = fixed u b + fixed v b := by
  unfold fixed
  rw [List.length_append, List.length_cons,
    show u.length + (v.length + 1) + 1 = u.length + 1 + (v.length + 1) by omega,
    sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [revAt_cut_left _ _ _ (by omega)]
  · apply sum_congr rfl
    intro i _
    simp only [revAt_cut_right, Nat.add_right_inj]

private theorem fixed_oddRow (w : Word) (b : Bool) : fixed w b = oddRow b true w := by
  induction w using row_induction b with
  | base w h => exact fixed_full h
  | step u v hu hv => rw [fixed_cut, oddRow_cut, hu, hv]

theorem flip_card (w : Word) (b : Bool) :
    Nat.card {i // flipAt w b i = i} = oddRow b true w := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, ← fixed_oddRow]
  unfold fixed
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [Fin.ext_iff, flipAt]

end Seaweed
