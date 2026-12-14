import IndexOne.Asymptotics
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The unique dominant simple pole

Subtract the coefficients of the principal part. The remaining power series
converges normally on a strictly larger disk. This proves the exact order
of the pole in Mathlib's meromorphic function API.
-/

noncomputable section
namespace Seaweed

open Filter
open scoped Topology

private theorem analytic_remainder (a : ℕ → ℝ) {ρ c θ B : ℝ}
    (hρ : 0 < ρ) (ht : 0 < θ) (ht' : θ < 1)
    (hb : ∀ n, |a n * ρ^n - c| ≤ B * θ^n) :
    ∃ R : ℝ, ρ < R ∧ ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | ‖z‖ < R} ∧
      ∀ z : ℂ, ‖z‖ < ρ →
        HasSum (fun n : ℕ => (a n : ℂ) * z^n) (H z + (c : ℂ) / (1 - z / ρ)) := by
  obtain ⟨r, hr, hr'⟩ := exists_between ((one_lt_inv₀ ht).mpr ht')
  have hr0 := zero_lt_one.trans hr
  have hR : ρ < r * ρ := lt_mul_of_one_lt_left hρ hr
  have hq : r * θ < 1 := by
    rw [← one_div] at hr'
    exact (lt_div_iff₀ ht).mp hr'
  let term (n : ℕ) (z : ℂ) := ((a n * ρ^n - c : ℝ) : ℂ) * (z / ρ)^n
  let H (z : ℂ) := ∑' n, term n z
  have hsum := (summable_geometric_of_lt_one (mul_nonneg hr0.le ht.le) hq).mul_left B
  have hbound (n : ℕ) (z : ℂ) (hz : ‖z‖ < r * ρ) :
      ‖term n z‖ ≤ B * (r * θ)^n := by
    have hw : ‖z / ρ‖ ≤ r := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      exact (div_le_iff₀ hρ).mpr hz.le
    unfold term
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_comm (r^n),
      ← mul_assoc]
    exact mul_le_mul (hb n) (pow_le_pow_left₀ (norm_nonneg _) hw n)
      (pow_nonneg (norm_nonneg _) _) ((abs_nonneg _).trans (hb n))
  have ho : IsOpen {z : ℂ | ‖z‖ < r * ρ} := isOpen_lt continuous_norm continuous_const
  refine ⟨r * ρ, hR, H, (Complex.analyticOnNhd_iff_differentiableOn ho).mpr ?_, ?_⟩
  · apply Complex.differentiableOn_tsum_of_summable_norm (F := term) hsum _ ho hbound
    intro n
    unfold term
    fun_prop
  intro z hz
  have hw : ‖z / ρ‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact (div_lt_one hρ).mpr hz
  have hg := (hasSum_geometric_of_norm_lt_one hw).mul_left (c : ℂ)
  have hs : HasSum (fun n => term n z) (H z) :=
    (Summable.of_norm_bounded _ hsum (fun n => hbound n z (hz.trans hR))).hasSum
  rw [div_eq_mul_inv (c : ℂ)]
  apply (hs.add hg).congr_fun
  intro n
  unfold term
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, ← add_mul, sub_add_cancel,
    mul_assoc, ← mul_pow, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ.ne')]

/-- The principal part has residue -ρc, and no other pole. -/
private theorem pole_order {H : ℂ → ℂ} {ρ c : ℂ} (hr : ρ ≠ 0) (hc : c ≠ 0)
    (hh : AnalyticAt ℂ H ρ) :
    ∃ hm : MeromorphicAt (fun z => H z + c / (1 - z / ρ)) ρ,
      hm.order = ((-1 : ℤ) : WithTop ℤ) := by
  have ha : AnalyticAt ℂ (fun z => 1 - z / ρ) ρ :=
    analyticAt_const.sub (analyticAt_id.div analyticAt_const hr)
  have hm : MeromorphicAt (fun z => H z + c / (1 - z / ρ)) ρ :=
    hh.meromorphicAt.add (analyticAt_const.meromorphicAt.div ha.meromorphicAt)
  refine ⟨hm, hm.order_eq_int_iff.mpr ⟨fun z => (z - ρ) * H z - ρ * c, ?_, ?_, ?_⟩⟩
  · exact ((analyticAt_id.sub analyticAt_const).mul hh).sub analyticAt_const
  · simp [hr, hc]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z - ρ ≠ 0 := sub_ne_zero.mpr hz
    rw [zpow_neg_one, smul_eq_mul, one_sub_div hr, div_div_eq_mul_div]
    have hne' : ρ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    field_simp
    ring

/-- The ordinary generating function has zero constant coefficient.
It extends beyond its convergence circle, with a unique pole of order one. -/
theorem dominant_pole {ρ : ℝ} (hs : IsRoot ρ) :
    ∃ R : ℝ, ρ < R ∧ ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | ‖z‖ < R} ∧
      (∀ z : ℂ, ‖z‖ < ρ →
        HasSum (fun n : ℕ => if n = 0 then 0 else (indexOnePairs n : ℂ) * z^n)
          (H z + (prefactor ρ : ℂ) / (1 - z / ρ))) ∧
      (∀ z : ℂ, ‖z‖ < R → z ≠ ρ →
        AnalyticAt ℂ (fun w => H w + (prefactor ρ : ℂ) / (1 - w / ρ)) z) ∧
      (∃ hm : MeromorphicAt (fun z => H z + (prefactor ρ : ℂ) / (1 - z / ρ)) (ρ : ℂ),
        hm.order = ((-1 : ℤ) : WithTop ℤ)) := by
  obtain ⟨hc, θ, B, ht, ht', hB, hb⟩ := optimal hs
  let a (n : ℕ) : ℝ := if n = 0 then 0 else indexOnePairs n
  have hb' : ∀ n, |a n * ρ^n - prefactor ρ| ≤ (B + prefactor ρ) * θ^n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [a, abs_of_pos hc] using hB
    · have h := hb n (Nat.one_le_iff_ne_zero.mpr hn)
      rw [inv_pow, div_inv_eq_mul] at h
      unfold a
      rw [if_neg hn]
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc.le) (pow_nonneg ht.le _))
  obtain ⟨R, hR, H, hh, heq⟩ := analytic_remainder a hs.1 ht ht' hb'
  have hr := Complex.ofReal_ne_zero.mpr hs.1.ne'
  have hρ : ‖(ρ : ℂ)‖ < R := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
  refine ⟨R, hR, H, hh, ?_, ?_, pole_order hr (Complex.ofReal_ne_zero.mpr hc.ne') (hh _ hρ)⟩
  · intro z hz
    apply (heq z hz).congr_fun
    intro n
    by_cases h : n = 0 <;> simp [a, h]
  · intro z hz hne
    have ha : AnalyticAt ℂ (fun w => 1 - w / (ρ : ℂ)) z :=
      analyticAt_const.sub (analyticAt_id.div analyticAt_const hr)
    have hna : 1 - z / (ρ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq hr).mp hne))
    exact (hh z hz).add (analyticAt_const.div ha hna)

end Seaweed
