import IndexOne.Perturb
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An exponential renewal theorem via an elementary contraction

All algebraic identities are identities in the formal power series ring. The
only analytic input is absolute summability and elementary real analysis.
-/

noncomputable section

open PowerSeries Finset Filter
open scoped Topology

namespace Renewal

local notation "cf" => coeff ℝ
local notation "PS" => PowerSeries ℝ

private abbrev SumOK (P : PS) := Summable (fun n => cf n P)
private abbrev mass (P : PS) := ∑' n, cf n P
private abbrev size (P : PS) := ∑' n, |cf n P|

/-- Absolute convergence at some point strictly larger than one. -/
private def Fast (P : PS) := ∃ s : ℝ, 1 < s ∧ SumOK (rescale s P)

private theorem prod_cf (P Q : PS) (n : ℕ) :
    cf n (P * Q) = ∑ i ∈ range (n+1), cf i P * cf (n-i) Q := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cf i P * cf j Q) n

private theorem product_sum {P Q : PS} (hp : SumOK P) (hq : SumOK Q) :
    HasSum (fun n => cf n (P * Q)) (mass P * mass Q) := by
  simp only [prod_cf]
  exact hasSum_sum_range_mul_of_summable_norm (f := fun n => cf n P) (g := fun n => cf n Q) (by simpa only [Real.norm_eq_abs] using hp.abs) (by simpa only [Real.norm_eq_abs] using hq.abs)

private theorem shrink {P : PS} {r s : ℝ} (hp : SumOK (rescale s P))
    (hr : 0 ≤ r) (hrs : r ≤ s) : SumOK (rescale r P) := by
  refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ hp.abs)
  intro n
  simp only [coeff_rescale, abs_mul, abs_pow, abs_of_nonneg hr,
    abs_of_nonneg (hr.trans hrs)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrs n) (abs_nonneg _)

private theorem Fast.sum {P : PS} (hp : Fast P) : SumOK P := by
  obtain ⟨s, hs, h⟩ := hp
  simpa using shrink h zero_le_one hs.le

private theorem Fast.mul {P Q : PS} (hp : Fast P) (hq : Fast Q) : Fast (P * Q) := by
  obtain ⟨s, hs, h₁⟩ := hp
  obtain ⟨t, ht, h₂⟩ := hq
  have h := lt_min hs ht
  have h' := zero_le_one.trans h.le
  refine ⟨min s t, h, ?_⟩
  rw [map_mul]
  exact (product_sum (shrink h₁ h' (min_le_left _ _)) (shrink h₂ h' (min_le_right _ _))).summable

private theorem Fast.sub {P Q : PS} (hp : Fast P) (hq : Fast Q) : Fast (P - Q) := by
  obtain ⟨s, hs, h₁⟩ := hp
  obtain ⟨t, ht, h₂⟩ := hq
  have h := lt_min hs ht
  have h' := zero_le_one.trans h.le
  refine ⟨min s t, h, ?_⟩
  simp only [SumOK, map_sub]
  exact (shrink h₁ h' (min_le_left _ _)).sub (shrink h₂ h' (min_le_right _ _))

private theorem Fast.add {P Q : PS} (hp : Fast P) (hq : Fast Q) : Fast (P + Q) := by
  obtain ⟨s, hs, h₁⟩ := hp
  obtain ⟨t, ht, h₂⟩ := hq
  have h := lt_min hs ht
  have h' := zero_le_one.trans h.le
  refine ⟨min s t, h, ?_⟩
  simp only [SumOK, map_add]
  exact (shrink h₁ h' (min_le_left _ _)).add (shrink h₂ h' (min_le_right _ _))

private theorem fast_C (a : ℝ) : Fast (C ℝ a) := by
  refine ⟨2, one_lt_two, ?_⟩
  rw [SumOK, ← summable_nat_add_iff 1]
  simp [coeff_rescale, coeff_C, summable_zero]

private theorem fast_one : Fast (1 : PS) := by simpa using fast_C 1

private theorem fast_X : Fast (X : PS) := by
  refine ⟨2, one_lt_two, ?_⟩
  rw [SumOK, ← summable_nat_add_iff 2]
  simp [coeff_rescale, coeff_X, summable_zero]

private theorem mass_C (a : ℝ) : mass (C ℝ a) = a := by
  simp [mass, coeff_C]

private theorem mass_one : mass (1 : PS) = 1 := by simpa using mass_C 1

private theorem mass_X : mass (X : PS) = 1 := by simp [mass, coeff_X]

private theorem mass_sub {P Q : PS} (hp : Fast P) (hq : Fast Q) :
    mass (P - Q) = mass P - mass Q := by
  simp only [mass, map_sub]
  exact hp.sum.tsum_sub hq.sum

private theorem mass_add {P Q : PS} (hp : Fast P) (hq : Fast Q) :
    mass (P + Q) = mass P + mass Q := by
  simp only [mass, map_add]
  exact hp.sum.tsum_add hq.sum

private theorem mass_mul {P Q : PS} (hp : Fast P) (hq : Fast Q) :
    mass (P * Q) = mass P * mass Q := (product_sum hp.sum hq.sum).tsum_eq

private theorem bound_fast {P : PS} {s B : ℝ} (hs : 1 < s)
    (h : ∀ n, |cf n (rescale s P)| ≤ B) : Fast P := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  have hs' : 0 < s := zero_lt_one.trans hs
  have hr' : 0 < r := zero_lt_one.trans hr
  refine ⟨r, hr, Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    ((summable_geometric_of_lt_one (div_nonneg hr'.le hs'.le)
      ((div_lt_one hs').mpr hrs)).mul_right B))⟩
  intro n
  nth_rw 1 [show r = s * (r / s) by field_simp]
  rw [← rescale_rescale, coeff_rescale, abs_mul, abs_pow,
    abs_of_pos (div_pos hr' hs')]
  exact mul_le_mul_of_nonneg_left (h n) (by positivity)

/-- The geometric series. Multiplying by geom 1 computes partial sums. -/
private def geom (a : ℝ) : PS := PowerSeries.mk fun n => a^n

private theorem geom_inv (a : ℝ) : (1 - C ℝ a * X) * geom a = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp [geom, coeff_mk, coeff_C_mul, coeff_zero_X_mul]
  | succ n =>
    simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, geom, coeff_mk, pow_succ, coeff_one,
      Nat.succ_ne_zero, if_false]
    ring

private theorem fast_geom {a : ℝ} (ha : 0 < a) (ha' : a < 1) : Fast (geom a) := by
  obtain ⟨s, hs, hsa⟩ := exists_between (one_lt_inv₀ ha |>.mpr ha')
  refine ⟨s, hs, ?_⟩
  have hs' := zero_lt_one.trans hs
  simp only [SumOK, coeff_rescale, geom, coeff_mk, ← mul_pow]
  exact summable_geometric_of_lt_one (by positivity) (by rw [← one_div] at hsa; exact (lt_div_iff₀ ha).mp hsa)

private theorem partial_cf (P : PS) (n : ℕ) :
    cf n (P * geom 1) = ∑ i ∈ range (n+1), cf i P := by
  simp [prod_cf, geom, coeff_mk]

private theorem tail {P : PS} {s : ℝ} (hs : 1 < s) (hp : SumOK (rescale s P)) (n : ℕ) :
    s^n * |cf n (P * geom 1) - mass P| ≤ size (rescale s P) := by
  have h := Fast.sum (P := P) ⟨s, hs, hp⟩
  have ha : Summable (fun k => cf (k + (n+1)) P) := (summable_nat_add_iff _).mpr h
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [partial_cf, mass, ← h.sum_add_tsum_nat_add (n+1), abs_sub_comm, add_sub_cancel_left]
  have ht : |∑' k, cf (k + (n+1)) P| ≤ ∑' k, |cf (k + (n+1)) P| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun k => cf (k+(n+1)) P)
      (by simpa only [Real.norm_eq_abs] using ha.abs)
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ s^n)).trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum_of_inj (fun k => k + (n+1)) (fun _ _ h' => Nat.add_right_cancel h')
    (fun _ _ => abs_nonneg _) ?_ (ha.abs.mul_left _) hp.abs
  intro i
  simp only [coeff_rescale, abs_mul, abs_pow, abs_of_pos hs0]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs.le (by omega)) (abs_nonneg _)

private theorem fast_partial {P : PS} (hp : Fast P) (hm : mass P = 0) :
    Fast (P * geom 1) := by
  obtain ⟨s, hs, h⟩ := hp
  refine bound_fast (s := s) (B := size (rescale s P)) hs (fun n => ?_)
  simpa only [coeff_rescale, abs_mul, abs_pow, abs_of_pos (zero_lt_one.trans hs),
    hm, sub_zero] using tail hs h n

private theorem fast_limit {P : PS} (hp : Fast P) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ B : ℝ, ∀ n, |cf n (P * geom 1) - mass P| ≤ B * θ^n := by
  obtain ⟨s, hs, h⟩ := hp
  have hs0 := zero_lt_one.trans hs
  refine ⟨s⁻¹, inv_pos.mpr hs0, inv_lt_one_of_one_lt₀ hs, size (rescale s P), fun n => ?_⟩
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < s^n), mul_comm]
  exact tail hs h n

/-- A strict ℓ¹ contraction bounds the solution coefficient by coefficient. -/
private theorem contract {R H U : PS} (hr : SumOK R) (hh : SumOK H)
    (hr0 : cf 0 R = 0) (hs : size R < 1) (heq : (1 - R) * U = H) :
    ∃ B : ℝ, ∀ n, |cf n U| ≤ B := by
  let B := size H / (1 - size R)
  have hs' : 0 < 1 - size R := sub_pos.mpr hs
  have hb : 0 ≤ B := div_nonneg (tsum_nonneg (fun _ => abs_nonneg _)) hs'.le
  have hb' : B * (1 - size R) = size H := div_mul_cancel₀ _ hs'.ne'
  have hu : U = H + R * U := by
    rw [← heq, sub_mul, one_mul, sub_add_cancel]
  refine ⟨B, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hbound : |cf n (R * U)| ≤ size R * B := by
      rw [prod_cf]
      calc
        _ ≤ ∑ i ∈ range (n+1), |cf i R * cf (n-i) U| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range (n+1), |cf i R| * B := by
          apply sum_le_sum
          intro i hi
          by_cases hi0 : i = 0
          · simp [hi0, hr0]
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (ih (n-i) (by have := mem_range.mp hi; omega))
            (abs_nonneg _)
        _ ≤ size R * B := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right
            (hr.abs.sum_le_tsum _ (fun _ _ => abs_nonneg _)) hb
    have hn : |cf n H| ≤ size H := hh.abs.le_tsum _ (fun _ _ => abs_nonneg _)
    rw [hu, map_add]
    exact (abs_add_le _ _).trans ((add_le_add hn hbound).trans (by linarith))

private theorem fast_contract {R H U : PS} (hr : Fast R) (hh : Fast H)
    (hr0 : cf 0 R = 0) (hs : size R < 1) (heq : (1 - R) * U = H) :
    Fast U := by
  obtain ⟨s, hs', hsR⟩ := hr
  obtain ⟨t, ht, htH⟩ := hh
  have hm := lt_min hs' ht
  have hmR := shrink hsR (zero_le_one.trans hm.le) (min_le_left _ _)
  simp only [SumOK, coeff_rescale] at hmR
  obtain ⟨r, hr, hrm, hsize⟩ := weighted_size_lt (fun n => cf n R) hm hmR hs
  have hr0' := zero_le_one.trans hr.le
  have hrR := shrink hsR hr0' (hrm.trans (min_le_left _ _))
  have hrH := shrink htH hr0' (hrm.trans (min_le_right _ _))
  have heq' := congrArg (rescale r) heq
  rw [map_mul, map_sub, map_one] at heq'
  obtain ⟨B, hb⟩ := contract hrR hrH (by simp only [coeff_rescale, hr0, mul_zero])
    (by simpa only [size, coeff_rescale] using hsize) heq'
  exact bound_fast hr hb

/-- Smoothing the increment law by removing a positive fraction of its
one-step mass yields a law with support all positive integers. -/
private theorem smooth_pos {P : PS} {a : ℝ}
    (hpn : ∀ n, 0 ≤ cf n P) (ha : 0 < a) (ha' : a < cf 1 P) :
    ∀ n, 0 < n → 0 < cf n ((P - C ℝ a * X) * geom a) := by
  intro n hn
  rw [prod_cf]
  refine sum_pos' (fun i _ => ?_) ⟨1, mem_range.mpr (by omega), ?_⟩
  · rw [map_sub, coeff_C_mul, coeff_X, geom, coeff_mk]
    refine mul_nonneg ?_ (pow_nonneg ha.le _)
    split_ifs with hi
    · simpa [hi] using ha'.le
    · simpa using hpn i
  · rw [map_sub, coeff_C_mul, coeff_one_X, mul_one, geom, coeff_mk]
    exact mul_pos (sub_pos.mpr ha') (pow_pos ha _)

private theorem tail_cf (P : PS) (n : ℕ) :
    cf n ((1 - P) * geom 1) = 1 - ∑ i ∈ range (n+1), cf i P := by
  rw [sub_mul, one_mul, map_sub, partial_cf]
  simp [geom, coeff_mk]

private theorem tail_positive {P : PS} (hp : Fast P) (hm : mass P = 1)
    (hp0 : cf 0 P = 0) (hpn : ∀ n, 0 ≤ cf n P) :
    0 < mass ((1 - P) * geom 1) := by
  have ht := fast_partial (fast_one.sub hp) (by rw [mass_sub fast_one hp, mass_one, hm, sub_self])
  refine lt_of_lt_of_le ?_ (ht.sum.le_tsum 0 ?_)
  · simp [tail_cf, hp0]
  · intro n _
    rw [tail_cf, sub_nonneg, ← hm]
    exact hp.sum.sum_le_tsum _ (fun i _ => hpn i)

private theorem fast_renewal {P U A : PS}
    (hp : Fast P) (hm : mass P = 1) (hp0 : cf 0 P = 0)
    (hp1 : 0 < cf 1 P) (hpn : ∀ n, 0 ≤ cf n P) (ha : Fast A)
    (heq : ((1 - P) * geom 1) * U = A) :
    Fast U := by
  let T := (1 - P) * geom 1
  have ht : Fast T := fast_partial (fast_one.sub hp)
    (by rw [mass_sub fast_one hp, mass_one, hm, sub_self])
  have htm : 0 < mass T := tail_positive hp hm hp0 hpn
  obtain ⟨a, ha0, ha1⟩ := exists_between (lt_min hp1 zero_lt_one)
  have ha' : a < 1 := ha1.trans_le (min_le_right _ _)
  let Q := (P - C ℝ a * X) * geom a
  have hg := fast_geom ha0 ha'
  have hq : Fast Q := (hp.sub ((fast_C a).mul fast_X)).mul hg
  have hq0 : cf 0 Q = 0 := by
    simp only [Q, prod_cf, Nat.zero_add, range_one, sum_singleton, map_sub, coeff_C_mul,
      coeff_zero_X, mul_zero, hp0, sub_zero, zero_mul]
  have hqm : mass Q = 1 := by
    have h := congrArg mass (geom_inv a)
    rw [mass_mul (fast_one.sub ((fast_C a).mul fast_X)) hg,
      mass_sub fast_one ((fast_C a).mul fast_X), mass_one] at h
    unfold Q
    rw [mass_mul (hp.sub ((fast_C a).mul fast_X)) hg,
      mass_sub hp ((fast_C a).mul fast_X), hm]
    exact h
  have hqp : ∀ n, 0 < n → 0 < cf n Q := smooth_pos hpn ha0 (ha1.trans_le (min_le_left _ _))
  have hx := fast_X.mul ht
  obtain ⟨d, _, hd⟩ := perturb (fun n => cf n Q) (fun n => cf n (X * T))
    (hqm ▸ hq.sum.hasSum : HasSum (fun n => cf n Q) 1) hx.sum
    (by change 0 < mass (X * T); rw [mass_mul fast_X ht, mass_X, one_mul]; exact htm)
    hq0 (coeff_zero_X_mul _) hqp
  let R := Q - C ℝ d * (X * T)
  let L := (1 - X) * geom a + C ℝ d * X
  have hr : Fast R := hq.sub ((fast_C d).mul hx)
  have hl : Fast L := ((fast_one.sub fast_X).mul hg).add ((fast_C d).mul fast_X)
  have he : 1 - R = L * T := by
    have ht' : (1 - X) * T = 1 - P := by
      have hi : (1 - X) * geom 1 = 1 := by simpa using geom_inv 1
      change (1 - X) * ((1 - P) * geom 1) = 1 - P
      rw [mul_left_comm, hi, mul_one]
    have hq' : 1 - Q = (1 - P) * geom a := by
      calc
        _ = (1 - C ℝ a * X) * geom a - Q := by rw [geom_inv]
        _ = _ := by unfold Q; ring
    unfold R L
    rw [← sub_add, hq', add_mul, mul_right_comm (1-X) (geom a) T, ht', mul_assoc (C ℝ d)]
  apply fast_contract hr (hl.mul ha)
  · simp only [R, map_sub, hq0, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero]
  · simpa only [size, R, map_sub, coeff_C_mul] using hd
  · rw [he, mul_assoc, show T * U = A from heq]

/-- Normalized renewal theorem for a real-valued, exponentially decaying
forcing term of positive total mass. -/
private theorem normalized {P W A : PS}
    (hp : Fast P) (hm : mass P = 1) (hp0 : cf 0 P = 0)
    (hp1 : 0 < cf 1 P) (hpn : ∀ n, 0 ≤ cf n P) (ha : Fast A)
    (ham : 0 < mass A) (heq : (1 - P) * W = A) :
    ∃ c θ : ℝ, c = mass A / mass ((1 - P) * geom 1) ∧ 0 < c ∧
      0 < θ ∧ θ < 1 ∧ ∃ B : ℝ, ∀ n, |cf n W - c| ≤ B * θ^n := by
  let T := (1 - P) * geom 1
  let U := (1 - X) * W
  have ht : Fast T := fast_partial (fast_one.sub hp)
    (by rw [mass_sub fast_one hp, mass_one, hm, sub_self])
  have htm : 0 < mass T := tail_positive hp hm hp0 hpn
  have hw : U * geom 1 = W := by
    have hi : (1 - X) * geom 1 = 1 := by simpa using geom_inv 1
    unfold U
    rw [mul_right_comm, hi, one_mul]
  have he : T * U = A := by
    unfold T
    rw [mul_assoc, mul_comm (geom 1), hw, heq]
  have hu := fast_renewal hp hm hp0 hp1 hpn ha he
  have hc : mass U = mass A / mass T := by
    rw [eq_div_iff htm.ne', mul_comm, ← mass_mul ht hu, he]
  obtain ⟨θ, hθ, hθ', B, hb⟩ := fast_limit hu
  rw [hw] at hb
  exact ⟨mass U, θ, hc, (hc.symm ▸ div_pos ham htm), hθ, hθ', B, hb⟩

private def weighted (f : ℕ → ℝ) (ρ : ℝ) : PS := rescale ρ (PowerSeries.mk f)

private theorem weighted_cf (f : ℕ → ℝ) (ρ : ℝ) (n : ℕ) :
    cf n (weighted f ρ) = f n * ρ^n := by
  rw [weighted, coeff_rescale, coeff_mk, mul_comm]

private theorem weighted_fast {f : ℕ → ℝ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    (hf : Summable (fun n => f n * R^n)) : Fast (weighted f ρ) := by
  refine ⟨R / ρ, (one_lt_div hρ).mpr hR, ?_⟩
  rw [weighted, rescale_rescale, mul_div_cancel₀ _ hρ.ne']
  change SumOK (weighted f R)
  simpa only [SumOK, weighted_cf] using hf

private theorem weighted_eq {f g a b : ℕ → ℝ} (ρ : ℝ)
    (hf : ∀ n, f n = g n + ∑ i ∈ range (n+1), a i * b (n-i)) :
    weighted f ρ = weighted g ρ + weighted a ρ * weighted b ρ := by
  have h : PowerSeries.mk f = PowerSeries.mk g + PowerSeries.mk a * PowerSeries.mk b := by
    ext n
    simp only [map_add, prod_cf, coeff_mk]
    exact hf n
  unfold weighted
  rw [h, map_add, map_mul]

/-- If V = E + M V and F = G + 2 L V, and M has unit mass at ρ,
then the coefficients of F multiplied by ρ^n approach a positive constant
at an exponential rate. The denominator in c is the total tail probability
of the normalized law, equivalently its first moment. -/
theorem exponential_boundary (G E M V F L : ℕ → ℝ) (ρ R : ℝ)
    (hV : ∀ n, V n = E n + ∑ i ∈ Finset.range (n+1), M i * V (n-i))
    (hF : ∀ n, F n = G n + 2 * ∑ i ∈ Finset.range (n+1), L i * V (n-i))
    (hG : Summable (fun n => G n * R^n))
    (hE : Summable (fun n => E n * R^n))
    (hL : Summable (fun n => L n * R^n))
    (hM : Summable (fun n => M n * R^n))
    (hρ : 0 < ρ) (hR : ρ < R)
    (hsum : HasSum (fun n => M n * ρ^n) 1)
    (hpos : 0 < ∑' n, E n * ρ^n)
    (hposL : 0 < ∑' n, L n * ρ^n)
    (hM1 : 0 < M 1) (hM0 : M 0 = 0) (hMn : ∀ n, 0 ≤ M n) :
    ∃ c θ : ℝ, c = 2 * (∑' n, L n * ρ^n) * (∑' n, E n * ρ^n) / (∑' k, (1 - ∑ i ∈ Finset.range (k+1), M i * ρ^i)) ∧ 0 < c ∧ 0 < θ ∧ θ < 1 ∧ ∃ C : ℝ, ∀ n : ℕ, |F n * ρ^n - c| ≤ C * θ^n := by
  have hV' : (1 - weighted M ρ) * weighted V ρ = weighted E ρ := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add]
    exact weighted_eq ρ hV
  have hF' : weighted F ρ = weighted G ρ +
      (weighted L ρ * weighted V ρ + weighted L ρ * weighted V ρ) := by
    have h : PowerSeries.mk F = PowerSeries.mk G + (PowerSeries.mk L * PowerSeries.mk V +
        PowerSeries.mk L * PowerSeries.mk V) := by
      ext n
      simp only [map_add, prod_cf, coeff_mk]
      simpa only [two_mul] using hF n
    unfold weighted
    rw [h, map_add, map_add, map_mul]
  let A := (1 - weighted M ρ) * weighted G ρ +
      (weighted L ρ * weighted E ρ + weighted L ρ * weighted E ρ)
  have heq : (1 - weighted M ρ) * weighted F ρ = A := by
    unfold A
    rw [hF', mul_add, mul_add, mul_left_comm _ (weighted L ρ), hV']
  have hg := weighted_fast hρ hR hG
  have hl := weighted_fast hρ hR hL
  have he := weighted_fast hρ hR hE
  have hm := weighted_fast hρ hR hM
  have ha : Fast A := ((fast_one.sub hm).mul hg).add ((hl.mul he).add (hl.mul he))
  have hmm : mass (weighted M ρ) = 1 := by
    simpa only [mass, weighted_cf] using hsum.tsum_eq
  have ham : mass A = 2 * (∑' n, L n * ρ^n) * (∑' n, E n * ρ^n) := by
    unfold A
    rw [mass_add ((fast_one.sub hm).mul hg) ((hl.mul he).add (hl.mul he)),
      mass_add (hl.mul he) (hl.mul he), mass_mul (fast_one.sub hm) hg,
      mass_sub fast_one hm, mass_one, hmm, mass_mul hl he]
    simp only [mass, weighted_cf]
    ring
  have ham' : 0 < mass A := by rw [ham]; positivity
  have hp0 : cf 0 (weighted M ρ) = 0 := by rw [weighted_cf, hM0, zero_mul]
  have hp1 : 0 < cf 1 (weighted M ρ) := by rw [weighted_cf]; positivity
  have hpn : ∀ n, 0 ≤ cf n (weighted M ρ) := fun n => by
    rw [weighted_cf]
    exact mul_nonneg (hMn n) (pow_nonneg hρ.le _)
  obtain ⟨c, θ, hc, hc', hθ, hθ', B, hb⟩ := normalized hm hmm hp0 hp1 hpn ha ham' heq
  refine ⟨c, θ, ?_, hc', hθ, hθ', B, ?_⟩
  · rw [hc, ham]
    simp only [mass, tail_cf, weighted_cf]
  · simpa only [weighted_cf] using hb

/-- If V = E + M V and F = G + 2 E V, and M has unit mass at ρ,
then the coefficients of F multiplied by ρ^n approach a positive constant
at an exponential rate. The denominator in c is the total tail probability
of the normalized law, equivalently its first moment. -/
theorem exponential (G E M V F : ℕ → ℝ) (ρ R : ℝ)
    (hV : ∀ n, V n = E n + ∑ i ∈ Finset.range (n+1), M i * V (n-i))
    (hF : ∀ n, F n = G n + 2 * ∑ i ∈ Finset.range (n+1), E i * V (n-i))
    (hG : Summable (fun n => G n * R^n))
    (hE : Summable (fun n => E n * R^n))
    (hM : Summable (fun n => M n * R^n))
    (hρ : 0 < ρ) (hR : ρ < R)
    (hsum : HasSum (fun n => M n * ρ^n) 1)
    (hpos : 0 < ∑' n, E n * ρ^n)
    (hM1 : 0 < M 1) (hM0 : M 0 = 0) (hMn : ∀ n, 0 ≤ M n) :
    ∃ c θ : ℝ, c = 2 * (∑' n, E n * ρ^n)^2 / (∑' k, (1 - ∑ i ∈ Finset.range (k+1), M i * ρ^i)) ∧ 0 < c ∧ 0 < θ ∧ θ < 1 ∧ ∃ C : ℝ, ∀ n : ℕ, |F n * ρ^n - c| ≤ C * θ^n := by
  simpa only [pow_two, mul_assoc] using
    exponential_boundary G E M V F E ρ R hV hF hG hE hE hM hρ hR hsum hpos hpos hM1 hM0 hMn

end Renewal
