import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Finset Topology

namespace Renewal

/-- Subtracting a small multiple of a positive-mass summable sequence from a
strictly positive probability distribution gives a strict ℓ¹ contraction.
Both sequences have their constant coefficient zero. -/
theorem perturb (p t : ℕ → ℝ) (hp : HasSum p 1) (ht : Summable t)
    (htp : 0 < ∑' n, t n) (hp0 : p 0 = 0) (ht0 : t 0 = 0)
    (hpos : ∀ n, 0 < n → 0 < p n) :
    ∃ d : ℝ, 0 < d ∧ (∑' n, |p n - d * t n|) < 1 := by
  -- Choose a tail where any possible loss from signs is small.
  obtain ⟨M, hM⟩ := ((tendsto_sum_nat_add (fun n => |t n|)).eventually
    (gt_mem_nhds (half_pos htp))).exists
  change (∑' n, |t (n + M)|) < (∑' n, t n) / 2 at hM
  -- On the finite prefix choose a positive perturbation preserving every sign.
  have hpre : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i ∈ range M, d * t i ≤ p i := by
    apply (range M).eventually_all.mpr
    intro i _
    rcases eq_or_ne i 0 with rfl | hi
    · simp [hp0, ht0]
    have h : Tendsto (fun d : ℝ => d * t i) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const (t i)
    exact (h.eventually (gt_mem_nhds (hpos i (Nat.pos_of_ne_zero hi)))).mono
      fun _ hlt => le_of_lt hlt
  obtain ⟨d, hd, hpre'⟩ := (eventually_mem_nhdsWithin.and hpre).exists
  change 0 < d at hd
  refine ⟨d, hd, ?_⟩
  have hq := hp.sub (ht.hasSum.mul_left d)
  have hs := (summable_nat_add_iff M).mpr hq.summable
  have ha := (summable_nat_add_iff M).mpr ht.abs
  have htail : (∑' n, |p (n + M) - d * t (n + M)|) ≤
      (∑' n, ((p (n + M) - d * t (n + M)) + 2 * d * |t (n + M)|)) := by
    apply hs.abs.tsum_le_tsum _ (hs.add (ha.mul_left (2 * d)))
    intro n
    have hpn : 0 ≤ p (n + M) := by
      rcases eq_or_ne (n + M) 0 with h | h
      · rw [h, hp0]
      exact (hpos _ (Nat.pos_of_ne_zero h)).le
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_left (le_abs_self (t (n + M))) hd.le]
    · linarith [mul_nonneg hd.le (abs_nonneg (t (n + M)))]
  rw [hs.tsum_add (ha.mul_left (2 * d)), tsum_mul_left] at htail
  have hprefix : (∑ i ∈ range M, |p i - d * t i|) =
      ∑ i ∈ range M, (p i - d * t i) :=
    sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (hpre' i hi))
  rw [← hq.summable.abs.sum_add_tsum_nat_add M, hprefix]
  have hsum := (hq.summable.sum_add_tsum_nat_add M).trans hq.tsum_eq
  linarith [mul_lt_mul_of_pos_left hM hd]

/-- Strict contraction persists when we increase the weight slightly. -/
theorem weighted_size_lt (p : ℕ → ℝ) {s : ℝ} (hs : 1 < s)
    (hp : Summable (fun n => s^n * p n)) (h : (∑' n, |p n|) < 1) :
    ∃ r : ℝ, 1 < r ∧ r ≤ s ∧ (∑' n, |r^n * p n|) < 1 := by
  have hcont : ContinuousOn (fun x : ℝ => ∑' n, |x^n * p n|) (Set.Icc 0 s) := by
    refine continuousOn_tsum (f := fun n (x : ℝ) => |x^n * p n|) (fun n =>
      ((continuous_id.pow n).mul continuous_const).abs.continuousOn) hp.abs ?_
    intro n x hx
    simp only [Real.norm_eq_abs, abs_abs, abs_mul, abs_pow, abs_of_nonneg hx.1,
      abs_of_nonneg (zero_le_one.trans hs.le)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 n) (abs_nonneg _)
  have h1 := hcont.continuousAt (Icc_mem_nhds zero_lt_one hs)
  have hlt : ∀ᶠ x in 𝓝[>] (1 : ℝ), (∑' n, |x^n * p n|) < 1 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact h1.eventually (gt_mem_nhds (by simpa using h))
  have hle : ∀ᶠ x in 𝓝[>] (1 : ℝ), x ≤ s :=
    (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds |>.mono (fun _ hx => hx.le)
  exact (eventually_mem_nhdsWithin.and (hle.and hlt)).exists

end Renewal
