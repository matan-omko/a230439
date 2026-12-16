import IndexOne.Base
import Mathlib.Tactic.Ring

/-! ## A uniform upper bound on words with no joint

Read the word in pairs of consecutive positions. At most seven two-letter
prefixes are possible. For any incoming parities exactly three of them have
cost zero (close no odd block). Each of the other four uses at least one of
the available odd blocks. An induction gives the polynomial overhead.
-/

namespace Seaweed
namespace Tiles

private def Cover (P : Word → Prop) (N : Nat) : Prop :=
  ∃ l : List Word, l.length ≤ N ∧ ∀ w, P w → w ∈ l

private theorem Cover.union {P Q : Word → Prop} {N M : Nat}
    (p : Cover P N) (q : Cover Q M) : Cover (fun w => P w ∨ Q w) (N+M) := by
  obtain ⟨a, ha, pa⟩ := p
  obtain ⟨b, hb, pb⟩ := q
  refine ⟨a ++ b, by rw [List.length_append]; omega, ?_⟩
  intro w hw
  exact List.mem_append.mpr (hw.imp (pa w) (pb w))

private theorem Cover.restrict {P Q : Word → Prop} {N M : Nat}
    (h : Cover P N) (hn : N ≤ M) (hp : ∀ w, Q w → P w) : Cover Q M := by
  obtain ⟨a, ha, pa⟩ := h
  exact ⟨a, Nat.le_trans ha hn, fun w hw => pa w (hp w hw)⟩

private def advance (r p : Bool) (a : Letter) : Bool :=
  if a = some r then true else !p

private def cost (r p : Bool) (a : Letter) : Nat :=
  if a = some r then (if p then 1 else 0) else 0

private def advance₂ (r p : Bool) (a b : Letter) : Bool :=
  advance r (advance r p a) b

private def cost₂ (r p : Bool) (a b : Letter) : Nat :=
  cost r p a + cost r (advance r p a) b

private def fees (p q : Bool) (a b : Letter) : Nat :=
  cost₂ true p a b + cost₂ false q a b

private theorem oddRow_cons (r p : Bool) (a : Letter) (w : Word) :
    oddRow r p (a :: w) = cost r p a + oddRow r (advance r p a) w := by
  unfold cost advance
  rw [oddRow]
  split <;> simp

private theorem oddRow_tile (r p : Bool) (a b : Letter) (w : Word) :
    oddRow r p (a :: b :: w) = cost₂ r p a b + oddRow r (advance₂ r p a b) w := by
  rw [oddRow_cons, oddRow_cons]
  exact (Nat.add_assoc _ _ _).symm

private theorem tail_irred {a : Letter} {w : Word} (h : Irred (a :: w)) : Irred w := by
  rintro u v rfl ⟨b, he, hs⟩
  cases u with
  | nil => simp [Ends] at he
  | cons c u =>
    apply h (a :: c :: u) v rfl
    exact ⟨b, by simpa [Ends, List.getLast?_cons] using he, hs⟩

private def valid (n : Nat) (p q : Bool) (k : Nat) (w : Word) : Prop :=
  w.length = n ∧ Irred w ∧ oddRow true p w + oddRow false q w ≤ k

private def budget (n k : Nat) := 3 ^ (n / 2 + 1) * (n + 1) ^ k

private def extra (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => budget n k

private def price (n k : Nat) (p q : Bool) (a b : Letter) : Nat :=
  if fees p q a b = 0 then budget n k else extra n k

private def tiled (n k : Nat) (p q : Bool) (a b : Letter) (w : Word) : Prop :=
  valid (n+2) p q k w ∧ ∃ v, w = a :: b :: v

private theorem tile_cover (n : Nat)
    (ih : ∀ p q k, Cover (valid n p q k) (budget n k))
    (p q : Bool) (k : Nat) (a b : Letter) :
    Cover (tiled n k p q a b) (price n k p q a b) := by
  have reduce (w : Word) (hw : valid (n+2) p q k (a :: b :: w)) :
      ∀ l, k ≤ l + fees p q a b →
        valid n (advance₂ true p a b) (advance₂ false q a b) l w := by
    intro l hl
    obtain ⟨hn, hir, hk⟩ := hw
    rw [oddRow_tile, oddRow_tile] at hk
    simp only [List.length_cons] at hn
    unfold fees at hl
    exact ⟨by omega, tail_irred (tail_irred hir), by omega⟩
  have build (l : Nat) (hl : k ≤ l + fees p q a b) :
      Cover (tiled n k p q a b) (budget n l) := by
    obtain ⟨xs, hxs, hc⟩ := ih (advance₂ true p a b) (advance₂ false q a b) l
    refine ⟨xs.map (fun w => a :: b :: w), by simpa using hxs, ?_⟩
    rintro _ ⟨hv, v, rfl⟩
    exact List.mem_map.mpr ⟨v, hc v (reduce v hv l hl), rfl⟩
  unfold price
  split
  · exact build k (by omega)
  · rename_i h
    cases k with
    | succ k => exact build k (by omega)
    | zero =>
      refine ⟨[], Nat.le_refl _, ?_⟩
      rintro _ ⟨⟨_, _, hk⟩, v, rfl⟩
      rw [oddRow_tile, oddRow_tile] at hk
      unfold fees at h
      omega

private theorem seven (n k : Nat) (p q : Bool) :
    price n k p q none none +
    price n k p q none (some false) +
    price n k p q none (some true) +
    price n k p q (some false) none +
    price n k p q (some true) none +
    price n k p q (some false) (some false) +
    price n k p q (some true) (some true) =
    3 * budget n k + 4 * extra n k := by
  cases p <;> cases q <;> simp [price, fees, cost₂, cost, advance] <;> omega

private theorem budget_step (n k : Nat) :
    3 * budget n k + 4 * extra n k ≤ budget (n+2) k := by
  have e : (n + 2) / 2 + 1 = n / 2 + 1 + 1 := by omega
  cases k with
  | zero =>
    simp only [budget, extra, e, Nat.pow_zero, Nat.mul_one, Nat.pow_succ 3 (n/2 + 1)]
    omega
  | succ k =>
    simp only [extra, budget, e, Nat.pow_succ (n+1) k, Nat.pow_succ (n+2+1) k,
      Nat.pow_succ 3 (n/2+1)]
    have aux := Nat.pow_le_pow_left (show n+1 ≤ n+2+1 by omega) k
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ aux))
    generalize 3 ^ (n/2+1) = t
    generalize (n+1) ^ k = u
    ring_nf
    omega

private theorem cover : ∀ (n : Nat) (p q : Bool) (k : Nat),
    Cover (valid n p q k) (budget n k)
  | 0, _, _, _ => by
    refine ⟨[[]], by simp [budget], ?_⟩
    rintro w ⟨hw, _⟩
    simp [List.length_eq_zero_iff.mp hw]
  | 1, _, _, k => by
    refine ⟨[[none], [some false], [some true]], ?_, ?_⟩
    · change 3 ≤ 3 * 2 ^ k
      have h := Nat.pow_le_pow_left (show 1 ≤ 2 by decide) k
      simp only [Nat.one_pow] at h
      omega
    rintro w ⟨hw, _⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hw
    cases a with
    | none => simp
    | some b => cases b <;> simp
  | n+2, p, q, k => by
    have C := tile_cover n (cover n) p q k
    have H := ((((((C none none).union (C none (some false))).union
      (C none (some true))).union (C (some false) none)).union
      (C (some true) none)).union (C (some false) (some false))).union
      (C (some true) (some true))
    refine H.restrict (by rw [seven]; exact budget_step n k) ?_
    intro w hw
    obtain ⟨a,b,v,rfl⟩ : ∃ a b v, w = a :: b :: v := by
      have h := hw.1
      cases w with
      | nil => simp at h
      | cons a w =>
        cases w with
        | nil => simp at h
        | cons b v => exact ⟨a,b,v,rfl⟩
    have options (c : Letter) : c = none ∨ c = some false ∨ c = some true := by
      cases c with
      | none => simp
      | some d => cases d <;> simp
    rcases options a with rfl | rfl | rfl <;> rcases options b with rfl | rfl | rfl <;>
      simp [tiled, hw]
    · exact hw.2.1 [some false] (some true :: v) rfl ⟨false, rfl, rfl⟩
    · exact hw.2.1 [some true] (some false :: v) rfl ⟨true, rfl, rfl⟩

end Tiles

open Tiles in
/-- Every collection of words with no joint and at most k odd blocks
has exponential growth rate at most √3. Here n is the number of letters. -/
theorem irred_bound_k (k : ℕ) (P : Word → Prop) (h : ∀ w, P w → Irred w ∧ Total w ≤ k)
    (n : ℕ) : count P n ≤ 3 ^ (n / 2 + 1) * (n + 1)^k := by
  obtain ⟨l, hl, hc⟩ := cover n true true k
  let f : {w : Word // w.length = n ∧ P w} → ↥l.toFinset :=
    fun w => ⟨w.1, List.mem_toFinset.mpr (hc w.1 ⟨w.2.1, h w.1 w.2.2⟩)⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (congrArg (fun x : ↥l.toFinset => x.1) hab)
  have hi := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := ↥l.toFinset), Fintype.card_coe] at hi
  exact hi.trans (l.toFinset_card_le.trans hl)

theorem irred_bound (P : Word → Prop) (h : ∀ w, P w → Irred w ∧ Total w ≤ 2)
    (n : ℕ) : count P n ≤ 3 ^ (n / 2 + 1) * (n + 1)^2 :=
  irred_bound_k 2 P h n

end Seaweed
