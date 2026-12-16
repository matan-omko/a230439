import IndexOne.StandardIndependentColor
import IndexOne.StandardGeneratorBound

/-! # Full matrix index for two independent rows, including intersections -/
namespace Seaweed.Standard
open Family

variable (K : Type) [Field K] [CharZero K]

theorem lieIndex_independent (X : Family) (r : ℕ) (hr : X.startsAt ≤ r) (p : Pair r)
    (ha : IndependentRow X r p.1) (hb : IndependentRow X r p.2) :
    Family.lieIndex (family K) X r p = X.index K r p := by
  apply le_antisymm _ (independent_le_index K X r hr p ha hb)
  have h := (generator_bound K X r hr p).trans (dim_independent_le K X r hr p ha hb)
  rw [← rank_independent K X r hr p ha hb] at h
  exact Nat.le_of_add_le_add_right h

theorem lieIndex_D2 (p : Pair 2) :
    Family.lieIndex (family K) .D 2 p = Family.index K .D 2 p := by
  have h (a : Composition (2+1)) : IndependentRow .D 2 a := by
    intro i j _ _
    simp [adjacent]
    omega
  exact lieIndex_independent K .D 2 (by decide) p (h _) (h _)

theorem lieNumber_D2 (k : ℕ) :
    Family.lieNumber (family K) .D k 2 = Family.D.number k 2 := by
  have he : lieIndex (family K) .D 2 = Family.index ℚ .D 2 :=
    funext fun p => (lieIndex_D2 K p).trans (Family.index_invariant K .D 2 p)
  unfold lieNumber number tally
  rw [he]

end Seaweed.Standard
