import IndexOne.SimpleEquality

/-!
# The cascade index of two independent rows

Each row spans its selected simple roots. Taking their union counts a
shared selection once in the joint span and once in each individual span.
The two cardinal bounds ensure that subtraction in ℕ loses no information.
-/

namespace Seaweed.Standard
open Family

theorem rank_independent (K : Type) [Field K] [CharZero K] (X : Family) (r : ℕ)
    (hr : X.startsAt ≤ r) (p : Pair r) (ha : IndependentRow X r p.1)
    (hb : IndependentRow X r p.2) :
    Family.index K X r p + 2 * Nat.card (active r p) =
      r + Fintype.card {i : Fin r // p.1 i = false} +
        Fintype.card {i : Fin r // p.2 i = false} := by
  let S : Set (Fin r) := {i | p.1 i = false}
  let T : Set (Fin r) := {i | p.2 i = false}
  have hu : Nat.card ↥(S ∪ T) ≤ Nat.card S + Nat.card T := by
    simpa only [Set.Nat.card_coe_set_eq] using Set.ncard_union_le S T
  have hrank : Nat.card ↥(S ∪ T) ≤ r := by
    simpa only [show Nat.card (Fin r) = r by simp] using
      Nat.card_le_card_of_injective (Subtype.val : ↥(S ∪ T) → Fin r) Subtype.val_injective
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  change X.index K r p + 2 * Nat.card ↥(S ∪ T) = r + Nat.card S + Nat.card T
  unfold Family.index
  dsimp only
  rw [simple_span K X r hr p.1 ha, simple_span K X r hr p.2 hb,
    ← Submodule.span_union, ← Set.image_union, simple_dimension K X r hr S,
    simple_dimension K X r hr T, simple_dimension K X r hr (S ∪ T)]
  omega

end Seaweed.Standard
