import IndexOne.Pole
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# One renewal kernel with arbitrary terminal data

The model consists of an exact rank enumeration and two summable terminal
counts.  The positive witness is needed for noncancellation at the root.
No identification with a Lie index is assumed or asserted here.
-/

noncomputable section
namespace Seaweed
open Filter Finset
open scoped Topology

structure Boundary where
  ordered : ℕ → ℕ
  H : ℕ → ℕ
  L : ℕ → ℕ
  renewal (n : ℕ) :
    ordered n = H n + 2 * ∑ i ∈ range (n+1), L i * V (n-i)
  H_sum : Summable (fun n => (H n : ℝ) * (50/87 : ℝ)^n)
  L_sum : Summable (fun n => (L n : ℝ) * (50/87 : ℝ)^n)
  witness : ∃ i, 0 < L i

namespace Boundary
variable (X : Boundary)

section Series
open PowerSeries

def series (a : ℕ → ℕ) : PowerSeries ℝ := PowerSeries.mk fun i => (a i : ℝ)

private theorem prod_cf (P Q : PowerSeries ℝ) (n : ℕ) :
    coeff ℝ n (P * Q) = ∑ i ∈ range (n+1), coeff ℝ i P * coeff ℝ (n-i) Q := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff ℝ i P * coeff ℝ j Q) n

theorem kernel_inverse :
    series V = series E * (1 - series M)⁻¹ := by
  have h : series V = series E + series M * series V := by
    ext n
    simp only [series, map_add, prod_cf, coeff_mk]
    exact_mod_cast V_rec n
  have h0 : constantCoeff ℝ (1 - series M) ≠ 0 := by
    simp [series, constantCoeff_mk, zero_M]
  rw [PowerSeries.eq_mul_inv_iff_mul_eq h0, mul_sub, mul_one, mul_comm (series V)]
  exact sub_eq_iff_eq_add.mpr h

theorem series_renewal :
    series X.ordered = series X.H + 2 * series X.L * series V := by
  rw [mul_assoc, two_mul]
  ext n
  simp only [series, map_add, prod_cf, coeff_mk]
  rw [← two_mul]
  exact_mod_cast X.renewal n

/-- Exact identity of formal series. No convergence or analytic continuation is needed. -/
theorem generating_function :
    series X.ordered = series X.H + 2 * series X.L * series E * (1 - series M)⁻¹ := by
  rw [X.series_renewal, kernel_inverse, ← mul_assoc]

/-- Eliminate the shared kernel between any two rank enumerations. -/
theorem comparison (Y : Boundary) :
    series Y.L * (series X.ordered - series X.H) =
    series X.L * (series Y.ordered - series Y.H) := by
  rw [X.series_renewal, Y.series_renewal]
  ring
end Series

theorem L_mass {ρ : ℝ} (hs : IsRoot ρ) : 0 < ∑' n, (X.L n : ℝ) * ρ^n := by
  have hp := hs.1
  have hl : Summable (fun n => (X.L n : ℝ) * ρ^n) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (root_bound hs).le n)
        (Nat.cast_nonneg _)) X.L_sum
  obtain ⟨j,hj⟩ := X.witness
  exact hl.tsum_pos (fun _ => by positivity) j
    (mul_pos (Nat.cast_pos.mpr hj) (pow_pos hp j))

def constant (ρ : ℝ) : ℝ :=
  2 * (∑' n, (X.L n : ℝ) * ρ^n) * (∑' n, (E n : ℝ) * ρ^n) /
    (∑' n : ℕ, (n : ℝ) * ((M n : ℝ) * ρ^n))

theorem estimate {ρ : ℝ} (hs : IsRoot ρ) :
    0 < X.constant ρ ∧ ∃ θ B : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧
      ∀ n : ℕ, |(X.ordered n : ℝ) * ρ^n - X.constant ρ| ≤ B * θ^n := by
  obtain ⟨c, θ, hc, hp, ht, hu, B, hB⟩ := Renewal.exponential_boundary
    (fun n => X.H n) (fun n => E n) (fun n => M n) (fun n => V n)
    (fun n => X.ordered n) (fun n => X.L n) ρ (50/87)
    (by intro n; dsimp only; exact_mod_cast V_rec n)
    (by intro n; dsimp only; exact_mod_cast X.renewal n)
    X.H_sum E_summable X.L_sum M_summable hs.1 (root_bound hs) hs.2 (E_at_root hs)
    (X.L_mass hs) (by dsimp only; exact_mod_cast pos_one)
    (by dsimp only; exact_mod_cast zero_M) (fun _ => Nat.cast_nonneg _)
  have hm := Renewal.summable_mean (fun n => (M n : ℝ)) hs.1 (root_bound hs) M_summable
  have he := Renewal.mean_eq _ (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le n))
    hs.2 hm
  rw [he] at hc
  have eq : c = X.constant ρ := hc
  rw [eq] at hp hB
  exact ⟨hp,θ,B,ht,hu,by simpa using (abs_nonneg _).trans (hB 0),hB⟩

theorem main_result :
    ∃ ρ : ℝ, IsRoot ρ ∧ (∀ x, IsRoot x → x = ρ) ∧ 87/50 < ρ⁻¹ ∧
      0 < X.constant ρ ∧ ∃ θ B : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧
        ∀ n : ℕ, |(X.ordered n : ℝ) / (ρ⁻¹)^n - X.constant ρ| ≤ B * θ^n := by
  obtain ⟨ρ, hs, hu⟩ := unique_positive_root
  obtain ⟨hp,θ,B,ht,hv,hb,h⟩ := X.estimate hs
  refine ⟨ρ,hs,hu,growth_lower hs,hp,θ,B,ht,hv,hb,?_⟩
  intro n
  rw [inv_pow, div_inv_eq_mul]
  exact h n

theorem dominant_pole {ρ : ℝ} (hs : IsRoot ρ) :
    ∃ R : ℝ, ρ < R ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h {z | ‖z‖ < R} ∧
      (∀ z : ℂ, ‖z‖ < ρ →
        HasSum (fun n : ℕ => (X.ordered n : ℂ) * z^n)
          (h z + (X.constant ρ : ℂ) / (1 - z / ρ))) ∧
      (∃ hm : MeromorphicAt (fun z => h z + (X.constant ρ : ℂ) / (1 - z / ρ)) (ρ : ℂ),
        hm.order = ((-1 : ℤ) : WithTop ℤ)) := by
  obtain ⟨hc,θ,B,ht,hu,_,hb⟩ := X.estimate hs
  obtain ⟨R,hr,h,ha,he⟩ := analytic_remainder (fun n => X.ordered n) hs.1 ht hu hb
  have hρ : ‖(ρ : ℂ)‖ < R := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
  exact ⟨R,hr,h,ha,by simpa using he,
    pole_order (Complex.ofReal_ne_zero.mpr hs.1.ne')
      (Complex.ofReal_ne_zero.mpr hc.ne') (ha _ hρ)⟩

theorem normalized_limit {ρ : ℝ} (hs : IsRoot ρ) :
    Tendsto (fun n : ℕ => (X.ordered n : ℝ) / (ρ⁻¹)^n) atTop (𝓝 (X.constant ρ)) := by
  obtain ⟨θ, B, ht, ht', _, hb⟩ := (X.estimate hs).2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hz : Tendsto (fun n : ℕ => B * θ^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht').const_mul B
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hz (Eventually.of_forall fun n => norm_nonneg _)
      (Eventually.of_forall fun n => by rw [Real.norm_eq_abs, inv_pow, div_inv_eq_mul]; exact hb n)

theorem growth_limits {ρ : ℝ} (hs : IsRoot ρ) :
    Tendsto (fun n : ℕ => (X.ordered n : ℝ)^((n : ℝ)⁻¹)) atTop (𝓝 ρ⁻¹) ∧
    Tendsto (fun n : ℕ => (X.ordered (n+1) : ℝ) / X.ordered n) atTop (𝓝 ρ⁻¹) :=
  ⟨Renewal.nth_root_limit (a := fun n => X.ordered n)
      (X.estimate hs).1 (inv_pos.mpr hs.1) (X.normalized_limit hs),
    Renewal.ratio_limit (a := fun n => X.ordered n)
      (X.estimate hs).1 (inv_pos.mpr hs.1) (X.normalized_limit hs)⟩

def mass (ρ : ℝ) := ∑' n, (X.L n : ℝ) * ρ^n

theorem constant_ratio (Y : Boundary) {ρ : ℝ} (hs : IsRoot ρ) :
    X.constant ρ / Y.constant ρ = X.mass ρ / Y.mass ρ := by
  have hY : 0 < Y.mass ρ := Y.L_mass hs
  rw [div_eq_div_iff (Y.estimate hs).1.ne' hY.ne']
  unfold constant mass
  ring

theorem relative_limit (Y : Boundary) {ρ : ℝ} (hs : IsRoot ρ) :
    Tendsto (fun n : ℕ => (X.ordered n : ℝ) / Y.ordered n) atTop
      (𝓝 (X.mass ρ / Y.mass ρ)) := by
  rw [← X.constant_ratio Y hs]
  have h := (X.normalized_limit hs).div (Y.normalized_limit hs) (Y.estimate hs).1.ne'
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact div_div_div_cancel_right₀ (pow_ne_zero n (inv_ne_zero hs.1.ne')) _ _

end Boundary
end Seaweed
