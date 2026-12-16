import IndexOne.Pole

/-!
Type C in last-joint normal form. See bcd/PROOF-B-C.md for the bijection and
the completeness of the terminal-word encoding. Codes are existential
certificates, so two descriptions of a word never increase its count.
-/

noncomputable section
namespace Seaweed.TypeC
open Finset

/-- Distances between cuts, ignoring the unfinished last block. -/
def parts (b : Bool) : ℕ → Word → List ℕ
  | _, [] => []
  | d, a :: w =>
    if a = some b then (d+1) :: parts b 0 w else parts b (d+1) w

def shrink (q y : ℕ) (ys : List ℕ) :=
  let k := y - q
  let b := q % k
  (k-b) :: (if b = 0 then ys else b :: ys)

/-- One step uses at least one unit of rank. -/
def accepts : ℕ → List ℕ → List ℕ → Bool
  | _, [], ys => !ys.isEmpty && ys.all (· == 1)
  | _, xs, [] => !xs.isEmpty && xs.all (· == 1)
  | 0, _ :: _, _ :: _ => false
  | n+1, x :: xs, y :: ys =>
    if x < y then accepts n xs (shrink x y ys)
    else if y < x then accepts n (shrink y x xs) ys
    else false

inductive Op where
  | skip | odd | even | turnEven | turnOdd
deriving DecidableEq

open Op
abbrev Script := List Op

/-- All scripts within the budget. Each skip represents two blanks. -/
def scripts (n : ℕ) : List Script :=
  [[]] ++
  (if 2 ≤ n then
     (scripts (n-2)).map (List.cons skip) ++
     (scripts (n-2)).map (List.cons odd) ++
     (scripts (n-2)).map (List.cons even)
   else []) ++
  (if 16 ≤ n then (scripts (n-16)).map (List.cons turnEven) else []) ++
  (if 17 ≤ n then (scripts (n-17)).map (List.cons turnOdd) else [])
termination_by n
decreasing_by all_goals omega

def render : Bool → Script → Word
  | _, [] => []
  | b, skip :: s => none :: none :: render b s
  | b, odd :: s => some b :: render b s
  | b, even :: s => none :: some b :: render b s
  | b, turnEven :: s => List.replicate 15 none ++ some (!b) :: render (!b) s
  | b, turnOdd :: s => List.replicate 16 none ++ some (!b) :: render (!b) s

abbrev Front (i : ℕ) := AtLength (fun w => Irred w ∧ Total w ≤ 18) i
abbrev Code (n : ℕ) :=
  Σ i : Fin (n+1), Front i.val × ↥(scripts (n-i.val)).toFinset × Bool × Fin (n+1)

def decode (n : ℕ) (c : Code n) : Word :=
  let p := c.2.1.val
  let m := p ++ render (p.getLast?.join.getD true) c.2.2.1.val
  let f := c.2.2.2.2.val
  m ++ List.replicate f none ++ List.replicate (n - m.length - f) (some c.2.2.2.1)

/-- A terminal is a joint-free certified word with a final cut. -/
def Terminal (w : Word) : Prop :=
  Irred w ∧ (∃ b, Ends b w) ∧
  accepts w.length (parts true 0 w) (parts false 0 w) = true ∧
  ∃ c : Code w.length, decode w.length c = w

def H := count Terminal
def L := count (fun w => Terminal w ∧ Starts true w)

/-- If a joint occurs, record its right-hand colour, the normalized last
piece and the reflected, colour-normalized type A prefix. -/
abbrev Normal (n : ℕ) :=
  AtLength Terminal n ⊕
    (Bool × (Σ i : Fin (n+1),
      AtLength (fun w => Terminal w ∧ Starts true w) i.val ×
      AtLength (fun w => Path w ∧ Starts true w) (n-i.val)))

def ordered (n : ℕ) := Nat.card (Normal n)

theorem renewal (n : ℕ) :
    ordered n = H n + 2 * ∑ i ∈ range (n+1), L i * V (n-i) := by
  unfold ordered Normal
  rw [Nat.card_sum, Nat.card_prod, Nat.card_sigma, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool]
  simp only [Nat.card_prod]
  rw [← Fin.sum_univ_eq_sum_range] <;>
    rfl

private theorem L_pos : 0 < L 1 := by
  let w : Word := [some true]
  have hi : Irred w := by
    intro u v h j
    have ha := List.length_pos_of_ne_nil (FirstJoint.left_nonempty j)
    have hb := List.length_pos_of_ne_nil (FirstJoint.right_nonempty j)
    have ht : w.length = 1 := rfl
    rw [h, List.length_append] at ht
    omega
  have he : Irred [] := by
    intro u v h j
    have ha := List.length_pos_of_ne_nil (FirstJoint.left_nonempty j)
    have ht := congrArg List.length h
    rw [List.length_append, List.length_nil] at ht
    omega
  have hs : [] ∈ (scripts 1).toFinset := by rw [scripts]; simp
  let c : Code 1 := ⟨⟨0,by decide⟩, ⟨[],rfl,he,by decide +kernel⟩,
    ⟨[],hs⟩,true,⟨0,by decide⟩⟩
  have hw : Terminal w := ⟨hi,⟨true,rfl⟩,by rfl,⟨c,rfl⟩⟩
  change 0 < Nat.card (AtLength (fun w => Terminal w ∧ Starts true w) 1)
  exact Nat.card_pos_iff.mpr ⟨⟨⟨w,rfl,hw,rfl⟩⟩, inferInstance⟩

abbrev q : ℝ := 26/15

private theorem price (n d : ℕ) (h : d ≤ n) :
    1000 * q^(n-d) = 1000 / q^d * q^n := by
  have e : q^n = q^d * q^(n-d) := by rw [← pow_add, Nat.add_sub_of_le h]
  have hq : 0 < q := by norm_num [q]
  rw [e, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hq d).ne']

set_option maxHeartbeats 800000 in
private theorem scripts_bound (n : ℕ) : ((scripts n).length : ℝ) ≤ 1000 * q^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have step (d : ℕ) (hd : 0 < d) (ops : List Script)
        (he : ops.length = (scripts (n-d)).length) :
        (((if d ≤ n then ops else []).length : ℕ) : ℝ) ≤ 1000 / q^d * q^n := by
      by_cases h : d ≤ n
      · rw [if_pos h, he, ← price _ _ h]
        exact ih _ (by omega)
      · rw [if_neg h, List.length_nil, Nat.cast_zero]
        unfold q
        positivity
    have h2 (o : Op) := step 2 (by decide) ((scripts (n-2)).map (List.cons o)) (List.length_map _)
    have h16 := step 16 (by decide) ((scripts (n-16)).map (List.cons turnEven)) (List.length_map _)
    have h17 := step 17 (by decide) ((scripts (n-17)).map (List.cons turnOdd)) (List.length_map _)
    have hbase : (1 : ℝ) ≤ q^n := one_le_pow₀ (by norm_num [q])
    have htotal : 1 + 3 * (1000 / q^2) + 1000 / q^16 + 1000 / q^17 ≤ 1000 := by
      norm_num [q]
    have ht := mul_le_mul_of_nonneg_right htotal (zero_le_one.trans hbase)
    have hsplit (a b c : List Script) :
        (if 2 ≤ n then a ++ b ++ c else []) =
          (if 2 ≤ n then a else []) ++ (if 2 ≤ n then b else []) ++
            (if 2 ≤ n then c else []) := by split <;> simp
    rw [scripts, hsplit]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.cast_add,
      Nat.cast_zero, Nat.cast_one]
    linarith only [ht,hbase,h2 skip,h2 odd,h2 even,h16,h17]

private theorem front_bound (n : ℕ) :
    (Nat.card (Front n) : ℝ) ≤ q^n * 3 * ((n:ℝ)+1)^18 := by
  have h : (Nat.card (Front n) : ℝ) ≤ (3 : ℝ)^(n/2+1) * ((n:ℝ)+1)^18 := by
    have e : Nat.card (Front n) ≤ 3 ^ (n / 2 + 1) * (n + 1)^18 :=
      irred_bound_k 18 (fun w => Irred w ∧ Total w ≤ 18) (fun _ hw => hw) n
    exact_mod_cast e
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [pow_succ]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ (q^2)^(n/2) := pow_le_pow_left₀ (by norm_num) (by norm_num [q]) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num [q]) (by omega)

set_option maxHeartbeats 800000 in
theorem code_bound (n : ℕ) :
    (Nat.card (Code n) : ℝ) ≤ 6000 * q^n * ((n:ℝ)+1)^20 := by
  unfold Code
  rw [Nat.card_sigma, Nat.cast_sum]
  refine le_trans (b := ∑ _i : Fin (n+1), 6000 * q^n * ((n:ℝ)+1)^19) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have hq : 0 < q := by norm_num [q]
    have hp := (front_bound i.val).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (show (i.val:ℝ)+1 ≤ (n:ℝ)+1 by exact_mod_cast Nat.add_le_add_right hi 1) 18)
      (by positivity))
    have hw : (Nat.card ↥(scripts (n-i.val)).toFinset : ℝ) ≤ 1000 * q^(n-i.val) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (Nat.cast_le.mpr ((scripts (n-i.val)).toFinset_card_le)).trans (scripts_bound _)
    simp only [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_eq_fintype_card (α := Fin (n+1)), Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    refine (mul_le_mul hp (mul_le_mul_of_nonneg_right hw
        (by positivity : (0:ℝ) ≤ 2 * ((n:ℝ)+1)))
        (by positivity) (by positivity)).trans ?_
    have e : q^n = q^i.val * q^(n-i.val) := by rw [← pow_add, Nat.add_sub_of_le hi]
    rw [e]
    exact le_of_eq (by ring)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

private theorem H_bound (n : ℕ) :
    (H n : ℝ) ≤ 6000 * q^n * ((n:ℝ)+1)^20 := by
  have witness (w : AtLength Terminal n) : ∃ c : Code n, decode n c = w.val := by
    rw [← w.property.1]
    exact w.property.2.2.2.2
  let f (w : AtLength Terminal n) := Classical.choose (witness w)
  have hf (w : AtLength Terminal n) : decode n (f w) = w.val :=
    Classical.choose_spec (witness w)
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext ((hf x).symm.trans ((congrArg (decode n) h).trans (hf y)))
  exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective f inj)).trans (code_bound n)

set_option maxHeartbeats 800000 in
private theorem H_sum : Summable (fun n => (H n : ℝ) * (50/87 : ℝ)^n) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 20 (r := q * (50/87 : ℝ))
    (by norm_num [q, Real.norm_eq_abs])
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left 7000
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ ht
  intro n
  refine (mul_le_mul_of_nonneg_right (H_bound n) (by positivity : (0:ℝ) ≤ (50/87)^n)).trans ?_
  push_cast
  rw [pow_succ _ n, mul_pow]
  have h : 0 ≤ ((n:ℝ)+1)^20 * (q^n * (50/87 : ℝ)^n) := by
    unfold q
    positivity
  unfold q at *
  linarith only [h]

private theorem L_sum : Summable (fun n => (L n : ℝ) * (50/87 : ℝ)^n) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ H_sum
  intro n
  have h : L n ≤ H n := count_mono (fun _ hw => hw.1) n
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

private theorem L_mass {ρ : ℝ} (hs : IsRoot ρ) : 0 < ∑' n, (L n : ℝ) * ρ^n := by
  have hp := hs.1
  have hl : Summable (fun n => (L n : ℝ) * ρ^n) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (root_bound hs).le n)
        (Nat.cast_nonneg _)) L_sum
  exact hl.tsum_pos (fun _ => by positivity) 1
    (mul_pos (Nat.cast_pos.mpr L_pos) (pow_pos hp 1))

def constant (ρ : ℝ) : ℝ :=
  2 * (∑' n, (L n : ℝ) * ρ^n) * (∑' n, (E n : ℝ) * ρ^n) /
    (∑' n : ℕ, (n : ℝ) * ((M n : ℝ) * ρ^n))

theorem estimate {ρ : ℝ} (hs : IsRoot ρ) :
    0 < constant ρ ∧ ∃ θ B : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧
      ∀ n : ℕ, |(ordered n : ℝ) * ρ^n - constant ρ| ≤ B * θ^n := by
  obtain ⟨c, θ, hc, hp, ht, hu, B, hB⟩ := Renewal.exponential_boundary
    (fun n => H n) (fun n => E n) (fun n => M n) (fun n => V n)
    (fun n => ordered n) (fun n => L n) ρ (50/87)
    (by intro n; dsimp only; exact_mod_cast V_rec n)
    (by intro n; dsimp only; exact_mod_cast renewal n)
    H_sum E_summable L_sum M_summable hs.1 (root_bound hs) hs.2 (E_at_root hs)
    (L_mass hs) (by dsimp only; exact_mod_cast pos_one)
    (by dsimp only; exact_mod_cast zero_M) (fun _ => Nat.cast_nonneg _)
  have hm := Renewal.summable_mean (fun n => (M n : ℝ)) hs.1 (root_bound hs) M_summable
  have he := Renewal.mean_eq _ (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le n))
    hs.2 hm
  rw [he] at hc
  have eq : c = constant ρ := hc
  rw [eq] at hp hB
  exact ⟨hp,θ,B,ht,hu,by simpa using (abs_nonneg _).trans (hB 0),hB⟩

theorem main_result :
    ∃ ρ : ℝ, IsRoot ρ ∧ (∀ x, IsRoot x → x = ρ) ∧ 87/50 < ρ⁻¹ ∧
      0 < constant ρ ∧ ∃ θ B : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧
        ∀ n : ℕ, |(ordered n : ℝ) / (ρ⁻¹)^n - constant ρ| ≤ B * θ^n := by
  obtain ⟨ρ, hs, hu⟩ := unique_positive_root
  obtain ⟨hp,θ,B,ht,hv,hb,h⟩ := estimate hs
  refine ⟨ρ,hs,hu,growth_lower hs,hp,θ,B,ht,hv,hb,?_⟩
  intro n
  rw [inv_pow, div_inv_eq_mul]
  exact h n

theorem dominant_pole {ρ : ℝ} (hs : IsRoot ρ) :
    ∃ R : ℝ, ρ < R ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h {z | ‖z‖ < R} ∧
      (∀ z : ℂ, ‖z‖ < ρ →
        HasSum (fun n : ℕ => (ordered n : ℂ) * z^n)
          (h z + (constant ρ : ℂ) / (1 - z / ρ))) ∧
      (∃ hm : MeromorphicAt (fun z => h z + (constant ρ : ℂ) / (1 - z / ρ)) (ρ : ℂ),
        hm.order = ((-1 : ℤ) : WithTop ℤ)) := by
  obtain ⟨hc,θ,B,ht,hu,_,hb⟩ := estimate hs
  obtain ⟨R,hr,h,ha,he⟩ := analytic_remainder (fun n => ordered n) hs.1 ht hu hb
  have hρ : ‖(ρ : ℂ)‖ < R := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
  exact ⟨R,hr,h,ha,by simpa using he,
    pole_order (Complex.ofReal_ne_zero.mpr hs.1.ne')
      (Complex.ofReal_ne_zero.mpr hc.ne') (ha _ hρ)⟩

end Seaweed.TypeC
