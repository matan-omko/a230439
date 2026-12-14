import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The total mass of the tail probabilities is the first moment.
A finite exponential moment ensures that this first moment is finite. -/

namespace Renewal

open Finset

/-- Each term with index n occurs exactly n times in the tails. -/
theorem mean_eq (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hs : HasSum p 1)
    (hmean : Summable (fun n : ℕ => (n : ℝ) * p n)) :
    (∑' k, (1 - ∑ i ∈ Finset.range (k+1), p i)) = ∑' n : ℕ, (n : ℝ) * p n := by
  let f (n k : ℕ) := if k < n then p n else 0
  have hrow (n : ℕ) : HasSum (f n) (n * p n) := by
    have h := hasSum_sum_of_ne_finset_zero (s := range n) (f := f n)
      (fun k hk => if_neg (mt mem_range.mpr hk))
    have e : (∑ k ∈ range n, f n k) = ∑ _ ∈ range n, p n :=
      sum_congr rfl fun k hk => if_pos (mem_range.mp hk)
    simpa only [e, sum_const, card_range, nsmul_eq_mul] using h
  have hcol (k : ℕ) : HasSum (fun n => f n k) (1 - ∑ i ∈ range (k+1), p i) := by
    let g (n : ℕ) := if k < n then 0 else p n
    have hg := hasSum_sum_of_ne_finset_zero (s := range (k+1)) (f := g)
      (fun n hn => if_pos (by simp only [mem_range] at hn; omega))
    have e : (∑ n ∈ range (k+1), g n) = ∑ n ∈ range (k+1), p n := by
      apply sum_congr rfl
      intro n hn
      rw [mem_range] at hn
      exact if_neg (by omega)
    rw [e] at hg
    convert hs.sub hg using 1
    funext n
    unfold f g
    split <;> simp
  have hnonneg : 0 ≤ Function.uncurry f := by
    intro nk
    change (0 : ℝ) ≤ if nk.2 < nk.1 then p nk.1 else 0
    split
    · exact hp _
    · exact le_rfl
  have hprod : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg hnonneg).mpr
    refine ⟨fun n => (hrow n).summable, ?_⟩
    change Summable (fun n => ∑' k, f n k)
    simp_rw [fun n => (hrow n).tsum_eq]
    exact hmean
  calc
    _ = ∑' k, ∑' n, f n k := tsum_congr fun k => (hcol k).tsum_eq.symm
    _ = ∑' n, ∑' k, f n k := hprod.tsum_comm
    _ = _ := tsum_congr fun n => (hrow n).tsum_eq

/-- A larger convergence radius controls multiplication by the index. -/
theorem summable_mean (p : ℕ → ℝ) {ρ R : ℝ} (hρ : 0 < ρ) (hr : ρ < R)
    (hs : Summable (fun n => p n * R^n)) :
    Summable (fun n : ℕ => (n : ℝ) * (p n * ρ^n)) := by
  have hR := hρ.trans hr
  have hratio := div_pos hρ hR
  have hgeom := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ / R)
    (by rw [Real.norm_eq_abs, abs_of_pos hratio]; exact (div_lt_one hR).mpr hr)
  obtain ⟨B, hB⟩ := hgeom.tendsto_atTop_zero.bddAbove_range
  apply Summable.of_norm_bounded _ (hs.abs.mul_left B)
  intro n
  have hb : (n : ℝ)^1 * (ρ / R)^n ≤ B := hB (Set.mem_range_self n)
  have eq : (n : ℝ) * (p n * ρ^n) = (n : ℝ)^1 * (ρ / R)^n * (p n * R^n) := by
    rw [pow_one, mul_mul_mul_comm, ← mul_pow, div_mul_cancel₀ _ hR.ne']
    ring
  rw [Real.norm_eq_abs, eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^1 * (ρ/R)^n)]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

end Renewal
