import IndexOne.Pairs
import Mathlib.Algebra.BigOperators.Ring.Finset
/-!
# An inclusion-exclusion formula for the original ordered pair count

The tests on the right use only equality of two independently reflected masks.
The orbit criterion, including the restriction to masks missing vertex zero,
is proved from the original definition of `Seaweed.IndexOne`.
-/

namespace Seaweed.MaskBridge
open Function Finset
open scoped Classical

abbrev Mask (n : ℕ) := Fin n → Bool

private def rowWord (u : List Bool) : Word := u.map fun b => if b then some true else none

private theorem reverse_eq (u : List Bool) : reverseBlock u = revAt true (rowWord u) := by
  have hv : ((rowWord u).map CutPair.encode).map Prod.fst = u := by
    unfold rowWord
    rw [List.map_map, List.map_map]
    exact (List.map_congr_left (g := id) (by intro b _; cases b <;> rfl)).trans (List.map_id u)
  have h := CutPair.reversal true (rowWord u)
  simpa only [if_true, hv] using h

variable {n : ℕ}

private theorem inRange (a : Composition n) (i : Fin n) :
    reverseBlock (List.ofFn a) i.val < n := by
  let w := rowWord (List.ofFn a)
  have h : w.length = n - 1 := by simp [w, rowWord]
  rw [reverse_eq]
  have hl := revAt_le true w (show i.val ≤ w.length by omega)
  change revAt true w i.val < n
  exact Nat.lt_of_le_of_lt hl (by have := i.isLt; omega)

/-- The row reversal restricted to the finite vertex set. -/
def row (a : Composition n) (i : Fin n) : Fin n :=
  ⟨reverseBlock (List.ofFn a) i.val, inRange a i⟩

theorem row_involutive (a : Composition n) : Involutive (row (n := n) a) := by
  intro i
  apply Fin.ext
  change reverseBlock (List.ofFn a) (reverseBlock (List.ofFn a) i.val) = i.val
  rw [reverse_eq]
  apply revAt_involutive
  simp only [rowWord, List.length_map, List.length_ofFn]
  omega

private theorem iter_val (a b : Composition n) (i : Fin n) (k : ℕ) :
    ((row a ∘ row b)^[k] i).val =
      (reverseBlock (List.ofFn a) ∘ reverseBlock (List.ofFn b))^[k] i.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    rfl

theorem orbit (a b : Composition n) :
    IndexOne (n := n) a b ↔ ∀ i j : Fin n, ∃ k : ℕ, (row a ∘ row b)^[k] i = j := by
  constructor
  · intro h i j
    obtain ⟨k, hk⟩ := h i.val j.val i.isLt j.isLt
    exact ⟨k, Fin.ext ((iter_val a b i k).trans hk)⟩
  · intro h i j hi hj
    obtain ⟨k, hk⟩ := h ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨k, (iter_val a b _ k).symm.trans (congrArg Fin.val hk)⟩

/-- All nonempty masks avoiding vertex zero. This is empty for n = 0 or n = 1. -/
def masks (n : ℕ) : Finset (Mask n) :=
  univ.filter fun m => (∃ i, m i = true) ∧ (∀ i : Fin n, i.val = 0 → m i = false)

private def Reach (P : Fin n → Fin n) (x y : Fin n) := ∃ k : ℕ, P^[k] x = y

private theorem Reach.trans {P : Fin n → Fin n} {x y z : Fin n}
    (h : Reach P x y) (g : Reach P y z) : Reach P x z := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := g
  exact ⟨l + k, iterate_add_apply _ _ _ _⟩

private theorem Reach.symm {P : Fin n → Fin n} {x y : Fin n}
    (h : Reach P x y) (hp : Injective P) : Reach P y x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, hl, hfix⟩ := (hp.iterate k).mem_periodicPts x
  cases l with
  | zero => omega
  | succ l =>
    refine ⟨k * l, ?_⟩
    rw [iterate_mul]
    exact hfix

/-- Failure of the orbit test is witnessed by a mask missing the root whose
two independently reversed images agree. -/
theorem criterion (a b : Composition n) :
    IndexOne (n := n) a b ↔ ∀ m ∈ masks n, m ∘ row a ≠ m ∘ row b := by
  rw [orbit]
  let P : Fin n → Fin n := row a ∘ row b
  have hb := row_involutive (n := n) b
  have hp : Injective P := (row_involutive (n := n) a).injective.comp hb.injective
  constructor
  · intro h m hm he
    obtain ⟨⟨i, hi⟩, hz⟩ := (mem_filter.mp hm).2
    let z : Fin n := ⟨0, by have := i.isLt; omega⟩
    have inv (x : Fin n) : m (P x) = m x := by
      simpa only [P, comp_apply, hb x] using congrFun he (row b x)
    obtain ⟨k, hk⟩ := h i z
    have H : m (P^[k] i) = true := by
      clear hk
      induction k with
      | zero => exact hi
      | succ k ih => rw [iterate_succ_apply', inv, ih]
    change P^[k] i = z at hk
    rw [hk, hz z rfl] at H
    contradiction
  · intro h i j
    let z : Fin n := ⟨0, by have := i.isLt; omega⟩
    let m (x : Fin n) := decide (¬ Reach P z x)
    have he : m ∘ row a = m ∘ row b := by
      funext x
      have step : Reach P (row b x) (row a x) := ⟨1, by simp [P, hb x]⟩
      have H : Reach P z (row a x) ↔ Reach P z (row b x) :=
        ⟨fun hx => hx.trans (step.symm hp), fun hx => hx.trans step⟩
      simp only [comp_apply, m, Bool.eq_iff_iff, decide_eq_true_eq, H]
    have all (y : Fin n) : Reach P z y := by
      by_contra hy
      apply h m _ he
      refine mem_filter.mpr ⟨mem_univ _, ⟨y, by simp [m, hy]⟩, ?_⟩
      intro x hx
      have hr : Reach P z x := ⟨0, Fin.ext hx.symm⟩
      simp [m, hr]
    exact ((all i).symm hp).trans (all j)

/-- For one candidate the signed sum is its single-orbit indicator. -/
theorem test (a b : Composition n) :
    (if IndexOne (n := n) a b then (1 : ℤ) else 0) =
      ∑ s ∈ (masks n).powerset, (-1 : ℤ) ^ s.card *
        (if ∀ m ∈ s, m ∘ row a = m ∘ row b then 1 else 0) := by
  let f : Mask n → ℤ := fun m => if m ∘ row a = m ∘ row b then -1 else 0
  trans ∏ m ∈ masks n, (1 + f m)
  · by_cases h : IndexOne (n := n) a b
    · rw [if_pos h]
      exact (prod_eq_one fun m hm => by simp [f, (criterion a b).mp h m hm]).symm
    · rw [if_neg h]
      rw [criterion] at h
      push_neg at h
      obtain ⟨m, hm, he⟩ := h
      exact (prod_eq_zero hm (by simp [f, he])).symm
  rw [prod_one_add]
  apply sum_congr rfl
  intro s _
  by_cases h : ∀ m ∈ s, m ∘ row a = m ∘ row b
  · rw [if_pos h, mul_one, ← prod_const]
    exact prod_congr rfl (fun m hm => if_pos (h m hm))
  · rw [if_neg h, mul_zero]
    push_neg at h
    obtain ⟨m, hm, he⟩ := h
    exact prod_eq_zero hm (if_neg he)

/-- Inclusion-exclusion for the very same count as the asymptotic theorem. -/
theorem formula (n : ℕ) :
    (indexOnePairs n : ℤ) =
      ∑ s ∈ (masks n).powerset, (-1 : ℤ) ^ s.card *
        ∑ p : Composition n × Composition n,
          if ∀ m ∈ s, m ∘ row p.1 = m ∘ row p.2 then 1 else 0 := by
  unfold indexOnePairs
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  simp_rw [test, mul_sum]
  exact sum_comm

/-- Equal images are counted by the sum of the squared fiber sizes. -/
private theorem collisions {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) :
    (∑ p : A × A, if f p.1 = f p.2 then (1 : ℤ) else 0) =
      ∑ b : B, (∑ a : A, if f a = b then (1 : ℤ) else 0) ^ 2 := by
  trans ∑ p : A × A, ∑ b : B,
    (if f p.1 = b then (1 : ℤ) else 0) * (if f p.2 = b then 1 else 0)
  · apply sum_congr rfl
    intro p _
    simp [ite_mul, eq_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type, pow_two, sum_mul]
  simp_rw [mul_sum]

/-- One row sends each mask in the chosen family to another mask. -/
def signature (s : Finset (Mask n)) (a : Composition n) : s → Mask n :=
  fun m => m.val ∘ row a

/-- Number of individual compositions implementing a specified map on the family. -/
def fiberSize (s : Finset (Mask n)) (t : s → Mask n) : ℤ :=
  ∑ a : Composition n, if signature s a = t then 1 else 0

/-- A signed sum of squares using only counts on single rows. The sign belongs to
the entire family of masks, so there is no signed-permutation hypothesis. -/
theorem squares (n : ℕ) :
    (indexOnePairs n : ℤ) =
      ∑ s ∈ (masks n).powerset, (-1 : ℤ) ^ s.card *
        ∑ t : s → Mask n, fiberSize s t ^ 2 := by
  rw [formula]
  apply sum_congr rfl
  intro s _
  unfold fiberSize
  rw [← collisions (signature s)]
  congr 1
  apply sum_congr rfl
  intro p _
  have h : (∀ m ∈ s, m ∘ row p.1 = m ∘ row p.2) ↔
      signature s p.1 = signature s p.2 :=
    ⟨fun hm => funext fun m => hm m.val m.property, fun he m hm => congrFun he ⟨m, hm⟩⟩
  simp only [h]

end Seaweed.MaskBridge
