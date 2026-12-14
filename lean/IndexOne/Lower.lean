import IndexOne.Base
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import IndexOne.Kernel

namespace Seaweed
open Certificate

theorem table_le (k : ℕ) (hk : k < 21) : T k ≤ M k := by
  obtain ⟨s, hs, hd, hw⟩ := witnesses k hk
  let X := {w : Word | w.length = k ∧ Path w ∧ Irred w ∧ Starts true w ∧ ∃ b, Ends b w}
  have hf : X.Finite := (List.finite_length_eq Letter k).subset (fun _ h => h.1)
  have hsub : (s.toFinset : Set Word) ⊆ X :=
    fun w h => hw w (List.mem_toFinset.mp (Finset.mem_coe.mp h))
  change T k ≤ Nat.card X
  rw [Set.Nat.card_coe_set_eq, ← hs, ← List.toFinset_card_of_nodup hd,
    ← Set.ncard_coe_Finset]
  exact Set.ncard_le_ncard hsub hf

theorem pos_one : 0 < M 1 := by
  exact (show 0 < T 1 by decide).trans_le (table_le 1 (by decide))

set_option maxHeartbeats 1000000 in
theorem lower : (1:ℝ) < ∑ i ∈ Finset.range 21, (M i : ℝ) * ((50:ℝ)/87)^i := by
  calc
    _ < ∑ i ∈ Finset.range 21, (T i : ℝ) * ((50:ℝ)/87)^i := by
      norm_num [Finset.sum_range_succ, T, table]
    _ ≤ _ := by
      refine Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact Nat.cast_le.mpr (table_le i (Finset.mem_range.mp hi))

/-- The coefficients are nonnegative and the certificate puts the series
strictly above one at the right endpoint. Uniform convergence on the interval
therefore gives an interior root of the renewal equation. -/
theorem root_ex (ms : Summable (fun n => (M n : ℝ) * (50 / 87 : ℝ)^n)) (m0 : M 0 = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 50 / 87 ∧ HasSum (fun n => (M n : ℝ) * ρ^n) 1 := by
  let f (n : ℕ) (x : ℝ) := (M n : ℝ) * x ^ n
  let r : ℝ := 50 / 87
  have hbound : ∀ n x, x ∈ Set.Icc 0 r → ‖f n x‖ ≤ f n r := by
    intro n x hx
    have hn : 0 ≤ f n x := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (Nat.cast_nonneg _)
  have hc : ContinuousOn (fun x => ∑' n, f n x) (Set.Icc 0 r) :=
    continuousOn_tsum (f := f)
      (fun _ => continuousOn_const.mul (continuousOn_id.pow _)) ms hbound
  have hm : (∑' n, f n 0) < 1 := by
    have he : ∀ n, f n 0 = 0 := by intro n; cases n <;> simp [f, m0]
    simp [he]
  have hp : 1 < (∑' n, f n r) :=
    lower.trans_le (ms.sum_le_tsum (Finset.range 21) (fun _ _ => by positivity))
  obtain ⟨ρ, hρ, h⟩ := intermediate_value_Ioo (by unfold r; norm_num) hc
    (show (1:ℝ) ∈ Set.Ioo _ _ from ⟨hm, hp⟩)
  have hs : Summable (fun n => f n ρ) :=
    Summable.of_norm_bounded _ ms (fun n => hbound n ρ ⟨hρ.1.le, hρ.2.le⟩)
  exact ⟨ρ, hρ.1, hρ.2, hs.hasSum_iff.mpr h⟩

end Seaweed
