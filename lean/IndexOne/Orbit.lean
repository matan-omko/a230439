import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
## The orbit test for a pair of involutions

Write P = A ∘ B. On a single orbit, number its vertices by k starting
at z. If A z has index j, then P^k z is fixed by A (respectively, B)
exactly when 2k (respectively, 2k+1) is j modulo the orbit size d.
The two possible codes are j and j+d, including when d = 1.

For the converse, the P-orbit of a fixed vertex of either involution
is invariant under both. Connectivity makes that orbit exhaustive.
-/

namespace Seaweed

open Function

namespace Orbit

variable {X : Type*} {A B : X → X}

private theorem reflect (ha : Involutive A) (hb : Involutive B) (z : X) (k : ℕ) :
    (A ∘ B)^[k] (A ((A ∘ B)^[k] z)) = A z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply' _ k z]
    simpa only [comp_apply, ha _, hb _] using ih

private theorem code_A (ha : Involutive A) (hb : Involutive B) (z : X) (k : ℕ) :
    A ((A ∘ B)^[k] z) = (A ∘ B)^[k] z ↔ (A ∘ B)^[2*k] z = A z := by
  rw [two_mul, iterate_add_apply]
  have h := (ha.injective.comp hb.injective).iterate k
  exact ⟨fun e => by rw [← e, reflect ha hb],
    fun e => h ((reflect ha hb z k).trans e.symm)⟩

private theorem code_B (ha : Involutive A) (hb : Involutive B) (z : X) (k : ℕ) :
    B ((A ∘ B)^[k] z) = (A ∘ B)^[k] z ↔ (A ∘ B)^[2*k+1] z = A z := by
  rw [two_mul, Nat.add_assoc, iterate_add_apply, iterate_succ_apply']
  have h := (ha.injective.comp hb.injective).iterate k
  constructor
  · intro e
    rw [comp_apply, e, reflect ha hb]
  · intro e
    exact ha.injective (h (e.trans (reflect ha hb z k).symm))

private theorem two_codes {Y : Type*} (c : Y → ℕ) (j d : ℕ) (hd : 0 < d)
    (hc : Injective c) (hr : ∀ y, c y = j ∨ c y = j + d)
    (hs : ∀ t, t = j ∨ t = j + d → ∃ y, c y = t) :
    Nat.card Y = 2 := by
  let f : Y → Bool := fun y => decide (c y = j)
  have hf : Bijective f := by
    constructor
    · intro x y h
      rw [Bool.eq_iff_iff] at h
      have he : c x = j ↔ c y = j := by simpa [f] using h
      apply hc
      have hx := hr x
      have hy := hr y
      omega
    · intro b
      cases b with
      | false =>
        obtain ⟨y, hy⟩ := hs (j + d) (Or.inr rfl)
        exact ⟨y, by simp [f, hy, Nat.ne_of_gt hd]⟩
      | true =>
        obtain ⟨y, hy⟩ := hs j (Or.inl rfl)
        exact ⟨y, by simp [f, hy]⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]
  rfl

private theorem two_fixed [Finite X] [Nonempty X] (ha : Involutive A) (hb : Involutive B)
    (h : ∀ x y, ∃ k : ℕ, (A ∘ B)^[k] x = y) :
    Nat.card {x // A x = x} + Nat.card {x // B x = x} = 2 := by
  classical
  obtain ⟨z⟩ := ‹Nonempty X›
  let P := A ∘ B
  let d := minimalPeriod P z
  have hd : 0 < d :=
    minimalPeriod_pos_of_mem_periodicPts ((ha.injective.comp hb.injective).mem_periodicPts z)
  have reach (x : X) : ∃ i < d, P^[i] z = x := by
    obtain ⟨k, hk⟩ := h z x
    exact ⟨k % d, Nat.mod_lt k hd, iterate_mod_minimalPeriod_eq.trans hk⟩
  choose rank hr hx using reach
  have rank_inj : Injective rank := by
    intro x y e
    exact (hx x).symm.trans (e ▸ hx y)
  have rank_iter (k : ℕ) (hk : k < d) : rank (P^[k] z) = k :=
    (iterate_eq_iterate_iff_of_lt_minimalPeriod (hr _) hk).mp (hx _)
  let j := rank (A z)
  have hj : j < d := hr _
  have codes (m : ℕ) (hm : m < 2*d) :
      P^[m] z = A z ↔ m = j ∨ m = j+d := by
    have small (k : ℕ) (hk : k < d) : P^[k] z = A z ↔ k = j :=
      ⟨fun e => (rank_iter k hk).symm.trans (congrArg rank e), fun e => e ▸ hx _⟩
    by_cases hl : m < d
    · rw [small m hl]
      omega
    · have decomp : P^[m] z = P^[m-d] z :=
        calc
          _ = P^[m-d+d] z := by rw [Nat.sub_add_cancel (by omega : d ≤ m)]
          _ = _ := iterate_add_minimalPeriod_eq
      rw [decomp, small _ (by omega)]
      omega
  let Y := {x // A x = x} ⊕ {x // B x = x}
  let c : Y → ℕ := Sum.elim (fun x => 2 * rank x.1) (fun x => 2 * rank x.1 + 1)
  rw [← Nat.card_sum]
  apply two_codes c j d hd
  · intro x y he
    cases x <;> cases y <;> simp only [c, Sum.elim_inl, Sum.elim_inr] at he <;>
      first | omega | congr 1; exact Subtype.ext (rank_inj (by omega))
  · intro y
    cases y with
    | inl x =>
      have he : A (P^[rank x.1] z) = P^[rank x.1] z := by rw [hx, x.2]
      exact (codes _ (Nat.mul_lt_mul_of_pos_left (hr x.1) (by decide))).mp
        ((code_A ha hb z (rank x.1)).mp he)
    | inr x =>
      have he : B (P^[rank x.1] z) = P^[rank x.1] z := by rw [hx, x.2]
      have hlt : 2 * rank x.1 + 1 < 2*d := by have := hr x.1; omega
      exact (codes _ hlt).mp ((code_B ha hb z (rank x.1)).mp he)
  · intro t ht
    have ht' : t < 2*d := by omega
    have he := (codes t ht').mpr ht
    have hk : t / 2 < d := by omega
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · have hte : 2 * (t / 2) = t := by omega
      refine ⟨Sum.inl ⟨P^[t/2] z, (code_A ha hb z _).mpr ?_⟩, ?_⟩
      · rw [hte]; exact he
      · change 2 * rank (P^[t/2] z) = t
        rw [rank_iter _ hk, hte]
    · have hte : 2 * (t / 2) + 1 = t := by omega
      refine ⟨Sum.inr ⟨P^[t/2] z, (code_B ha hb z _).mpr ?_⟩, ?_⟩
      · rw [hte]; exact he
      · change 2 * rank (P^[t/2] z) + 1 = t
        rw [rank_iter _ hk, hte]

private def Reach (P : X → X) (x y : X) : Prop := ∃ k : ℕ, P^[k] x = y

private theorem Reach.trans {P : X → X} {x y z : X}
    (h : Reach P x y) (g : Reach P y z) : Reach P x z := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨n, rfl⟩ := g
  exact ⟨n + m, iterate_add_apply _ _ _ _⟩

private theorem Reach.symm [Finite X] {P : X → X} {x y : X} (h : Reach P x y)
    (hp : Injective P) : Reach P y x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm, hfix⟩ := (hp.iterate k).mem_periodicPts x
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨k * m, ?_⟩
    rw [iterate_mul]
    exact hfix

private theorem from_endpoint [Finite X] (ha : Involutive A) (hb : Involutive B)
    (z : X) (hz : A z = z ∨ B z = z)
    (hc : ∀ f : X → Bool, (∀ x, f (A x) = f x) → (∀ x, f (B x) = f x) →
      ∀ x y, f x = f y) :
    ∀ x y, ∃ k : ℕ, (A ∘ B)^[k] x = y := by
  classical
  let P := A ∘ B
  have hp : Injective P := ha.injective.comp hb.injective
  have hz' : Reach P z (A z) := by
    rcases hz with h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, congrArg A h⟩
  have underA (x : X) (hx : Reach P z x) : Reach P z (A x) := by
    obtain ⟨k, rfl⟩ := hx
    exact hz'.trans (Reach.symm ⟨k, reflect ha hb z k⟩ hp)
  have underB (x : X) (hx : Reach P z x) : Reach P z (B x) := by
    have h := underA (P x) (hx.trans ⟨1, rfl⟩)
    simpa only [P, comp_apply, ha _] using h
  let f : X → Bool := fun x => decide (Reach P z x)
  have inv (g : X → X) (hg : Involutive g)
      (hi : ∀ x, Reach P z x → Reach P z (g x)) : ∀ x, f (g x) = f x := by
    intro x
    rw [Bool.eq_iff_iff]
    simp only [f, decide_eq_true_eq]
    exact ⟨fun e => by simpa only [hg x] using hi (g x) e, hi x⟩
  have all (x : X) : Reach P z x := by
    have he := hc f (inv A ha underA) (inv B hb underB) x z
    have hz0 : Reach P z z := ⟨0, rfl⟩
    simpa [f, hz0] using he
  exact fun x y => ((all x).symm hp).trans (all y)

end Orbit

/-- A product of two involutions has one orbit precisely if their graph
is connected and there are exactly two fixed points, counted with multiplicity. -/
theorem orbit_iff {X : Type*} [Finite X] [Nonempty X] (A B : X → X)
    (ha : Involutive A) (hb : Involutive B) :
    (∀ x y, ∃ k : ℕ, (A ∘ B)^[k] x = y) ↔
      ((∀ f : X → Bool, (∀ x, f (A x) = f x) → (∀ x, f (B x) = f x) → ∀ x y, f x = f y) ∧
      Nat.card {x // A x = x} + Nat.card {x // B x = x} = 2) := by
  constructor
  · intro h
    refine ⟨?_, Orbit.two_fixed ha hb h⟩
    intro f hA hB x y
    obtain ⟨k, rfl⟩ := h x y
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', comp_apply, hA, hB, ih]
  · rintro ⟨hc, hn⟩
    rw [← Nat.card_sum] at hn
    obtain ⟨u⟩ := (Nat.card_pos_iff.mp (by omega :
      0 < Nat.card ({x // A x = x} ⊕ {x // B x = x}))).1
    cases u with
    | inl x => exact Orbit.from_endpoint ha hb x.1 (.inl x.2) hc
    | inr x => exact Orbit.from_endpoint ha hb x.1 (.inr x.2) hc

end Seaweed
