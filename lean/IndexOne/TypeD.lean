import IndexOne.TypeC

/-!
An ordered type D object in last-joint normal form. The short endpoint
is included in the word tested for joints, the pins are excluded.
See bcd/PROOF-D.md for the bijection with standard seaweeds. Certificates
are propositions. Different choices of a script give the same object.
-/
noncomputable section
namespace Seaweed.TypeD

open Finset
open TypeC (Code decode parts shrink q)

/-- The two terminal languages. Here ys is the residual full row. -/
def tailOK (t : ℕ) (ys : List ℕ) : Bool :=
  if t % 2 == 0 then ys.all (· == 1)
  else match ys.reverse with
    | [] => false
    | h :: v => (h == 2 || h == 3) && v.all (· == 1)

def reduce (t : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], ys => tailOK t ys
  | _, xs, [] => tailOK t xs
  | 0, _ :: _, _ :: _ => false
  | n+1, x :: xs, y :: ys =>
    if x < y then reduce t n xs (shrink x y ys)
    else if y < x then reduce t n (shrink y x xs) ys
    else false

def shortEnd (w : Word) : ℕ :=
  min (parts true 0 w).sum (parts false 0 w).sum

/-- The sign flag is available exactly when the full last part is nonsingleton. -/
def validB (s : Bool) (w : Word) : Bool :=
  let x := parts true 0 w
  let y := parts false 0 w
  let t := w.length - shortEnd w
  let full := if x.sum == w.length then x else y
  (max x.sum y.sum == w.length) && decide (2 ≤ t) &&
    (!s || full.getLast? != some 1) && reduce t w.length x y

def Valid (s : Bool) (w : Word) : Prop :=
  validB s w = true ∧ Irred (w.take (shortEnd w))

/-- Erase up to two cuts just before the final endpoint. -/
def restore (u : Fin 3) (w : Word) : Word :=
  w.take (w.length - (u.val+1)) ++ List.replicate u.val none ++ w.drop (w.length-1)

abbrev Board (n : ℕ) := Bool × AtLength (fun _ => True) n
abbrev Packet (n : ℕ) := Bool × Fin 3 × Code n
def unpack (n : ℕ) (c : Packet n) : Bool × Word :=
  (c.1, restore c.2.1 (decode n c.2.2))

abbrev Terminal (n : ℕ) :=
  {b : Board n // Valid b.1 b.2.val ∧
    ∃ c : Packet n, unpack n c = (b.1,b.2.val)}
abbrev Initial (n : ℕ) :=
  {b : Terminal n // 0 < shortEnd b.val.2.val ∧ Starts true b.val.2.val}
abbrev Crossing (n : ℕ) :=
  Bool × AtLength (fun w => Path w ∧ 2 * (w.length+1) = n) (n/2-1)

def J (n : ℕ) := Nat.card (Crossing n) + Nat.card (Terminal n)
def I (n : ℕ) := Nat.card (Initial n)

abbrev Normal (n : ℕ) :=
  (Crossing n ⊕ Terminal n) ⊕
    (Bool × (Σ i : Fin (n+1), Initial i.val ×
      AtLength (fun w => Path w ∧ Starts true w) (n-i.val)))

def ordered (n : ℕ) := Nat.card (Normal n)

theorem renewal (n : ℕ) :
    ordered n = J n + 2 * ∑ i ∈ range (n+1), I i * V (n-i) := by
  unfold ordered Normal J
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_sigma,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  rw [← Fin.sum_univ_eq_sum_range] <;> rfl

private theorem single_irred : Irred [some true] := by
  intro u v h j
  have hu := List.length_pos_of_ne_nil (FirstJoint.left_nonempty j)
  have hv := List.length_pos_of_ne_nil (FirstJoint.right_nonempty j)
  have he := congrArg List.length h
  simp only [List.length_cons, List.length_nil, List.length_append] at he
  omega

/-- Short row (1), full row (3), two pins. -/
theorem initial_witness : 0 < I 3 := by
  let w : Word := [some true, none, some false]
  have hs : [] ∈ (TypeC.scripts 2).toFinset := by rw [TypeC.scripts]; simp
  let c : Code 3 := ⟨⟨1,by decide⟩, ⟨[some true],rfl,single_irred,by decide +kernel⟩,
    ⟨[],hs⟩,false,⟨1,by decide⟩⟩
  let b : Board 3 := ⟨false,w,rfl,trivial⟩
  have valid : Valid false w := ⟨rfl,single_irred⟩
  let t : Terminal 3 := ⟨b,valid,⟨false,0,c⟩,rfl⟩
  have ht : Nonempty (Initial 3) := ⟨⟨t,by change 0 < 1; decide,rfl⟩⟩
  exact Nat.card_pos_iff.mpr ⟨ht,inferInstance⟩

private theorem packet_bound (n : ℕ) :
    (Nat.card (Terminal n) : ℝ) ≤ 36000 * q^n * ((n:ℝ)+1)^20 := by
  have witness (b : Terminal n) : ∃ c : Packet n,
      unpack n c = (b.val.1,b.val.2.val) := b.property.2
  choose f hf using witness
  have inj : Function.Injective f := by
    intro b d h
    have e := (hf b).symm.trans ((congrArg (unpack n) h).trans (hf d))
    exact Subtype.ext (Prod.ext (congrArg Prod.fst e) (Subtype.ext (congrArg Prod.snd e)))
  have hle : (Nat.card (Terminal n) : ℝ) ≤ Nat.card (Packet n) :=
    Nat.cast_le.mpr (Nat.card_le_card_of_injective f inj)
  unfold Packet at hle
  simp only [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat] at hle
  linarith only [hle, TypeC.code_bound n]

private theorem ternary (P : Word → Prop) (k : ℕ) :
    Nat.card (AtLength P k) ≤ 3^k := by
  let f : AtLength P k → List.Vector Letter k := fun x => ⟨x.val,x.property.1⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have e := Nat.card_le_card_of_injective f inj
  rw [Nat.card_congr (Equiv.vectorEquivFin Letter k),
    Nat.card_eq_fintype_card (α := Fin k → Letter),
    Fintype.card_fun, Fintype.card_fin] at e
  have hc : Fintype.card Letter = 3 := by simp [Letter]
  rwa [hc] at e

private theorem cross_bound (n : ℕ) :
    (Nat.card (Crossing n) : ℝ) ≤ 2 * q^n := by
  unfold Crossing
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ (3:ℝ)^(n/2-1) := by
      exact_mod_cast ternary (fun w => Path w ∧ 2*(w.length+1) = n) (n/2-1)
    _ ≤ (q^2)^(n/2-1) := pow_le_pow_left₀ (by norm_num) (by norm_num [q]) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num [q]) (by omega)

private theorem J_bound (n : ℕ) :
    (J n : ℝ) ≤ 36002 * q^n * ((n:ℝ)+1)^20 := by
  have hq : 0 < q := by norm_num [q]
  have hpoly : (1:ℝ) ≤ ((n:ℝ)+1)^20 := one_le_pow₀ (by simp)
  have h := mul_le_mul_of_nonneg_left hpoly (by positivity : (0:ℝ) ≤ 2*q^n)
  rw [J, Nat.cast_add]
  linarith only [cross_bound n, packet_bound n, h]

theorem J_sum : Summable (fun n => (J n : ℝ) * (50/87 : ℝ)^n) := by
  have hg := summable_pow_mul_geometric_of_norm_lt_one 20
    (r := q * (50/87 : ℝ)) (by norm_num [q, Real.norm_eq_abs])
  have hb := ((summable_nat_add_iff 1).mpr hg).mul_left 40000
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hb
  intro n
  refine (mul_le_mul_of_nonneg_right (J_bound n) (by positivity : (0:ℝ) ≤ (50/87)^n)).trans ?_
  push_cast
  rw [pow_succ _ n, mul_pow]
  have hq : 0 < q := by norm_num [q]
  have h : 0 ≤ ((n:ℝ)+1)^20 * (q^n * (50/87 : ℝ)^n) := by positivity
  unfold q at *
  linarith only [h]

theorem I_sum : Summable (fun n => (I n : ℝ) * (50/87 : ℝ)^n) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ J_sum
  intro n
  have h : I n ≤ J n := by
    have ht : I n ≤ Nat.card (Terminal n) :=
      Nat.card_le_card_of_injective (fun x : Initial n => x.val) Subtype.val_injective
    exact ht.trans (Nat.le_add_left _ _)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

private theorem positive {ρ : ℝ} (hs : IsRoot ρ) :
    0 < ∑' n, (I n : ℝ) * ρ^n := by
  have hρ := hs.1
  have hi : Summable (fun n => (I n : ℝ) * ρ^n) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le (root_bound hs).le n)
        (Nat.cast_nonneg _)) I_sum
  exact hi.tsum_pos (fun _ => by positivity) 3
    (mul_pos (Nat.cast_pos.mpr initial_witness) (pow_pos hρ 3))

def constant (ρ : ℝ) : ℝ :=
  2 * (∑' n, (I n : ℝ) * ρ^n) * (∑' n, (E n : ℝ) * ρ^n) /
    (∑' n : ℕ, (n : ℝ) * ((M n : ℝ) * ρ^n))

/-- Type A supplies the kernel, the incoming series and all root witnesses. -/
theorem estimate {ρ : ℝ} (hs : IsRoot ρ) :
    0 < constant ρ ∧ ∃ θ B : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ n, |(ordered n : ℝ) * ρ^n - constant ρ| ≤ B * θ^n := by
  have h := Renewal.exponential_boundary
    (fun n => J n) (fun n => E n) (fun n => M n) (fun n => V n)
    (fun n => ordered n) (fun n => I n) ρ (50/87)
    (by intro n; dsimp only; exact_mod_cast V_rec n)
    (by intro n; dsimp only; exact_mod_cast renewal n)
    J_sum E_summable I_sum M_summable hs.1 (root_bound hs) hs.2 (E_at_root hs)
    (positive hs) (by dsimp only; exact_mod_cast pos_one)
    (by dsimp only; exact_mod_cast zero_M) (fun _ => Nat.cast_nonneg _)
  obtain ⟨c,θ,hc,hp,ht,hu,B,hb⟩ := h
  have hm := Renewal.summable_mean (fun n => (M n : ℝ)) hs.1 (root_bound hs) M_summable
  rw [Renewal.mean_eq _ (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le n))
    hs.2 hm] at hc
  have e : c = constant ρ := hc
  rw [e] at hp hb
  exact ⟨hp,θ,B,ht,hu,hb⟩

theorem main_result :
    ∃ ρ : ℝ, IsRoot ρ ∧ (∀ x, IsRoot x → x = ρ) ∧ 87/50 < ρ⁻¹ ∧
      0 < constant ρ ∧ ∃ θ B : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧
        ∀ n, |(ordered n : ℝ) / (ρ⁻¹)^n - constant ρ| ≤ B * θ^n := by
  obtain ⟨ρ,hs,hu⟩ := unique_positive_root
  obtain ⟨hp,θ,B,ht,hv,h⟩ := estimate hs
  refine ⟨ρ,hs,hu,growth_lower hs,hp,θ,B,ht,hv,?_,?_⟩
  · simpa using (abs_nonneg _).trans (h 0)
  · intro n
    rw [inv_pow,div_inv_eq_mul]
    exact h n

theorem dominant_pole {ρ : ℝ} (hs : IsRoot ρ) :
    ∃ R : ℝ, ρ < R ∧ ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | ‖z‖ < R} ∧
      (∀ z : ℂ, ‖z‖ < ρ →
        HasSum (fun n : ℕ => (ordered n : ℂ) * z^n)
          (H z + (constant ρ : ℂ) / (1 - z / ρ))) ∧
      (∃ hm : MeromorphicAt (fun z => H z + (constant ρ : ℂ) / (1 - z / ρ)) (ρ : ℂ),
        hm.order = ((-1 : ℤ) : WithTop ℤ)) := by
  obtain ⟨hc,θ,B,ht,hu,hb⟩ := estimate hs
  obtain ⟨R,hr,H,ha,he⟩ := analytic_remainder (fun n => ordered n) hs.1 ht hu hb
  have hρ : ‖(ρ : ℂ)‖ < R := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
  exact ⟨R,hr,H,ha,by simpa using he,
    pole_order (Complex.ofReal_ne_zero.mpr hs.1.ne')
      (Complex.ofReal_ne_zero.mpr hc.ne') (ha _ hρ)⟩

end Seaweed.TypeD
