import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The root and ratio tests both recover the same exponential growth rate. -/

namespace Renewal

open Filter Topology

theorem nth_root_limit {a : ℕ → ℝ} {L c : ℝ} (hc : 0 < c) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => a n / L^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (a n)^((n : ℝ)⁻¹)) atTop (𝓝 L) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht := (h.rpow hinv (Or.inl hc.ne')).mul_const L
  rw [Real.rpow_zero, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h.eventually (lt_mem_nhds hc)] with n hn hpos
  have ha : 0 < a n := by
    simpa only [div_mul_cancel₀ _ (pow_ne_zero n hL.ne')] using mul_pos hpos (pow_pos hL n)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Real.div_rpow ha.le (pow_nonneg hL.le n), ← Real.rpow_natCast_mul hL.le,
    mul_inv_cancel₀ hn', Real.rpow_one, div_mul_cancel₀ _ hL.ne']

theorem ratio_limit {a : ℕ → ℝ} {L c : ℝ} (hc : 0 < c) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => a n / L^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => a (n+1) / a n) atTop (𝓝 L) := by
  have ht := ((h.comp (tendsto_add_atTop_nat 1)).div h hc.ne').mul_const L
  rw [div_self hc.ne', one_mul] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change a (n+1) / L^(n+1) / (a n / L^n) * L = a (n+1) / a n
  rw [div_div_div_comm, pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero n hL.ne'),
    div_mul_cancel₀ _ hL.ne']

end Renewal
