import IndexOne.Tiles
import IndexOne.Lower
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absolute convergence up to a rational point beyond the root. -/

namespace Seaweed

theorem irred_summable (P : Word → Prop)
    (h : ∀ w, P w → Irred w ∧ Total w ≤ 2) :
    Summable (fun n => (count P n : ℝ) * (50/87 : ℝ)^n) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 2
    (r := (26/15 : ℝ)*(50/87)) (by norm_num [Real.norm_eq_abs])
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ ht
  intro n
  have hpow : (3:ℝ)^(n/2+1) ≤ (26/15 : ℝ)^n * 3 := by
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    calc
      _ ≤ ((26/15 : ℝ)^2)^(n/2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hc : (count P n : ℝ) ≤ (3:ℝ)^(n/2+1) * ((n:ℝ)+1)^2 := by
    exact_mod_cast irred_bound P h n
  apply le_trans (mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))) (by positivity))
  push_cast
  rw [pow_succ _ n, mul_pow]
  have hn : 0 ≤ ((n:ℝ)+1)^2 * ((26/15 : ℝ)^n * (50/87 : ℝ)^n) := by positivity
  linarith only [hn]

theorem G_summable : Summable (fun n => (G n : ℝ) * (50/87 : ℝ)^n) :=
  irred_summable _ (fun _ h => ⟨h.2, h.1.2.le⟩)

theorem E_summable : Summable (fun n => (E n : ℝ) * (50/87 : ℝ)^n) :=
  irred_summable _ (fun _ h => ⟨h.2.1, h.1.2.le⟩)

theorem M_summable : Summable (fun n => (M n : ℝ) * (50/87 : ℝ)^n) :=
  irred_summable _ (fun _ h => ⟨h.2.1, h.1.2.le⟩)

theorem zero_M : M 0 = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨w, hw, _, _, ha, _⟩
  rw [List.length_eq_zero_iff.mp hw] at ha
  simp [Starts] at ha

def IsRoot (x : ℝ) : Prop := 0 < x ∧ HasSum (fun n => (M n : ℝ) * x^n) 1

theorem root_exists : ∃ x, IsRoot x ∧ x < 50/87 := by
  obtain ⟨x, hx, hxr, he⟩ := root_ex M_summable zero_M
  exact ⟨x, ⟨hx, he⟩, hxr⟩

private theorem no_smaller {x y : ℝ} (hx : IsRoot x) (hy : IsRoot y) (hxy : x < y) :
    False := by
  have h := Summable.tsum_lt_tsum (i := 1)
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy.le n)
      (Nat.cast_nonneg (M n)))
    (by simpa only [pow_one] using mul_lt_mul_of_pos_left hxy
          (show 0 < (M 1 : ℝ) by exact_mod_cast pos_one))
    hx.2.summable hy.2.summable
  rw [hx.2.tsum_eq, hy.2.tsum_eq] at h
  exact (lt_irrefl _ h)

theorem root_unique {x y : ℝ} (hx : IsRoot x) (hy : IsRoot y) : x = y :=
  le_antisymm (le_of_not_gt (no_smaller hy hx)) (le_of_not_gt (no_smaller hx hy))

end Seaweed
