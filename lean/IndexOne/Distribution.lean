import IndexOne.Profile

/-!
# A positive sum of squares for the complete index distribution

A row has a size d and permits certain colors. The only geometric input
is the count of common colorings of two rows. For classical cascades the
colors are vectors of r coordinates over an alphabet of cardinality B².
The geometric input and the Lie index formula are separate hypotheses.
-/
namespace Seaweed.Profile
open Finset
open scoped Classical
noncomputable section

variable {A W : Type} [Fintype A] [Fintype W]
variable (ok : A → W → Prop) (d : A → ℕ) (c : A → A → ℕ) (r B : ℕ)

def indexValue (a b : A) := (r - c a b) + (d a + d b - c a b)

def energy : ℕ :=
  ∑ w : W, (∑ a : A, if ok a w then B ^ d a else 0) ^ 2

/-- The number of assignments common to a pair is determined by its rank. -/
def ColorLaw : Prop :=
  ∀ a b : A, (univ.filter (fun w : W => ok a w ∧ ok b w)).card = (B^2)^(r - c a b)

/-- Positive integer evaluation of the whole index polynomial. -/
theorem distribution (hc : ∀ a b, c a b ≤ r ∧ c a b ≤ d a + d b)
    (h : ColorLaw ok c r B) :
    energy ok d B = B^r * ∑ p : A × A, B ^ indexValue d c r p.1 p.2 := by
  have hs (w : W) :
      (∑ a : A, if ok a w then B ^ d a else 0) ^ 2 =
      ∑ p : A × A, if ok p.1 w ∧ ok p.2 w then B^(d p.1 + d p.2) else 0 := by
    rw [pow_two, sum_mul, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    by_cases ha : ok a w <;> by_cases hb : ok b w <;> simp [ha,hb,pow_add]
  unfold energy
  simp_rw [hs]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  dsimp only
  rw [← sum_filter, sum_const, smul_eq_mul, h a b, ← pow_mul, ← pow_add, ← pow_add]
  have hh := hc a b
  unfold indexValue
  congr 1
  omega

/-- If the base exceeds the number of ordered pairs, the first digit
of the normalized sum counts exactly those of index zero. -/
theorem zero_digit (hc : ∀ a b, c a b ≤ r ∧ c a b ≤ d a + d b)
    (h : ColorLaw ok c r B) (hb : Fintype.card (A × A) < B) :
    (energy ok d B / B^r) % B =
      (univ.filter (fun p : A × A => indexValue d c r p.1 p.2 = 0)).card := by
  have hp : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hb
  rw [distribution ok d c r B hc h, Nat.mul_div_cancel_left _ (pow_pos hp _)]
  let f (p : A × A) := indexValue d c r p.1 p.2
  have he (p : A × A) : B ^ f p =
      (if f p = 0 then 1 else 0) + B * (if f p = 0 then 0 else B ^ (f p - 1)) := by
    cases f p with
    | zero => simp
    | succ n => simp [pow_succ, Nat.mul_comm]
  change (∑ p, B ^ f p) % B = (univ.filter (fun p => f p = 0)).card
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, Nat.add_mul_mod_self_left, sum_boole]
  exact Nat.mod_eq_of_lt ((card_filter_le _ _).trans_lt (by rwa [card_univ]))

end
end Seaweed.Profile
