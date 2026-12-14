import IndexOne.Counting
import IndexOne.Pairs
import IndexOne.Radius
import IndexOne.Mean
import IndexOne.Exponential
import IndexOne.Corollaries

/-!
# Exponential asymptotics for the single-orbit count

* `indexOnePairs n` is defined on *all* ordered pairs of cut sets in Pairs.lean.
* `M k` and `E k` count irreducible pieces on k+1 vertices, see Base.lean.
* `IsRoot ρ` means ρ is positive and the series M at ρ sums to one.
* `main_result` has no hypotheses. Its constants are uniquely specified by
  the series, and the error estimate holds at every positive index.
-/

noncomputable section
namespace Seaweed

open Filter
open scoped Topology

def prefactor (ρ : ℝ) : ℝ :=
  ρ * (2 * (∑' n, (E n : ℝ) * ρ^n)^2 /
     (∑' n : ℕ, (n : ℝ) * ((M n : ℝ) * ρ^n)))

theorem unique_positive_root : ∃! ρ, IsRoot ρ := by
  obtain ⟨ρ, hs, _⟩ := root_exists
  exact ⟨ρ, hs, fun _ h => root_unique h hs⟩

theorem root_bound {ρ : ℝ} (hs : IsRoot ρ) : ρ < 50/87 := by
  obtain ⟨x, hx, hr⟩ := root_exists
  exact root_unique hs hx ▸ hr

theorem growth_lower {ρ : ℝ} (hs : IsRoot ρ) : (87:ℝ)/50 < ρ⁻¹ := by
  rw [← one_div, lt_div_iff₀ hs.1]
  linarith [root_bound hs]

private theorem E_at_root {ρ : ℝ} (hs : IsRoot ρ) :
    0 < ∑' n, (E n : ℝ) * ρ^n := by
  have h₀ := hs.1
  have he : Summable (fun n => (E n : ℝ) * ρ^n) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le (root_bound hs).le n)
        (Nat.cast_nonneg _)) E_summable
  have h₁ : M 1 ≤ E 1 := count_mono (fun _ hw => ⟨hw.1, hw.2.1, hw.2.2.1⟩) 1
  have h₂ : 0 < (E 1 : ℝ) := Nat.cast_pos.mpr (pos_one.trans_le h₁)
  exact he.tsum_pos (fun _ => by positivity) 1 (mul_pos h₂ (pow_pos h₀ 1))

/-- The shift from words to compositions contributes one factor of ρ. -/
theorem optimal {ρ : ℝ} (hs : IsRoot ρ) :
    0 < prefactor ρ ∧ ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧
    ∀ n : ℕ, 1 ≤ n →
      |(indexOnePairs n : ℝ) / (ρ⁻¹)^n - prefactor ρ| ≤ C * θ^n := by
  have hρ := hs.1
  have hR := root_bound hs
  obtain ⟨c, θ, heq, hc, ht, ht', B, hb⟩ := Renewal.exponential
    (fun n => G n) (fun n => E n) (fun n => M n) (fun n => V n) (fun n => F n)
    ρ (50/87) (by intro n; dsimp only; exact_mod_cast V_rec n) (by intro n; dsimp only; exact_mod_cast F_rec n)
    G_summable E_summable M_summable hρ hR hs.2 (E_at_root hs)
    (by dsimp only; exact_mod_cast pos_one) (by dsimp only; exact_mod_cast zero_M) (fun _ => Nat.cast_nonneg _)
  have hmean := Renewal.summable_mean (fun n => (M n : ℝ)) hρ hR M_summable
  have hid := Renewal.mean_eq _ (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ.le n))
      hs.2 hmean
  rw [hid] at heq
  have hp : prefactor ρ = ρ * c := by rw [heq]; rfl
  have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (hb 0)
  refine ⟨hp.symm ▸ mul_pos hρ hc, θ, ρ * B / θ, ht, ht', by positivity, ?_⟩
  rintro (_ | n) hn
  · omega
  rw [indexOnePairs_succ, hp, inv_pow, div_inv_eq_mul, pow_succ, pow_succ]
  calc
    _ = ρ * |(F n : ℝ) * ρ^n - c| := by
      rw [show (F n : ℝ) * (ρ^n * ρ) - ρ * c = ρ * ((F n : ℝ) * ρ^n - c) by ring,
          abs_mul, abs_of_pos hρ]
    _ ≤ ρ * (B * θ^n) := mul_le_mul_of_nonneg_left (hb n) hρ.le
    _ = _ := by field_simp; ring

theorem normalized_limit {ρ : ℝ} (hs : IsRoot ρ) :
    Tendsto (fun n : ℕ => (indexOnePairs n : ℝ) / (ρ⁻¹)^n) atTop (𝓝 (prefactor ρ)) := by
  obtain ⟨θ, C, ht, ht', _, hb⟩ := (optimal hs).2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hz : Tendsto (fun n : ℕ => C * θ^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht').const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hz (Eventually.of_forall fun n => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun n hn => by rw [Real.norm_eq_abs]; exact hb n hn)

/-- The original asymptotic problem, including two equivalent growth limits. -/
theorem main_result :
    ∃ ρ : ℝ, IsRoot ρ ∧ (∀ x, IsRoot x → x = ρ) ∧ 87/50 < ρ⁻¹ ∧
      0 < prefactor ρ ∧
      (∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧
        ∀ n : ℕ, 1 ≤ n →
          |(indexOnePairs n : ℝ) / (ρ⁻¹)^n - prefactor ρ| ≤ C * θ^n) ∧
      Tendsto (fun n : ℕ => (indexOnePairs n : ℝ) / (ρ⁻¹)^n) atTop (𝓝 (prefactor ρ)) ∧
      Tendsto (fun n : ℕ => (indexOnePairs n : ℝ)^((n : ℝ)⁻¹)) atTop (𝓝 ρ⁻¹) ∧
      Tendsto (fun n : ℕ => (indexOnePairs (n+1) : ℝ) / (indexOnePairs n : ℝ))
        atTop (𝓝 ρ⁻¹) := by
  obtain ⟨ρ, hs, hu⟩ := unique_positive_root
  have h := normalized_limit hs
  have ho := optimal hs
  have hl := inv_pos.mpr hs.1
  exact ⟨ρ, hs, hu, growth_lower hs, ho.1, ho.2, h,
    Renewal.nth_root_limit (a := fun n => indexOnePairs n) ho.1 hl h,
    Renewal.ratio_limit (a := fun n => indexOnePairs n) ho.1 hl h⟩

end Seaweed
