import IndexOne.StandardIndependentTriples
import IndexOne.StandardIndependentRank
import IndexOne.StandardGeneratorDim

/-!
# Lower bound for two independent rows, allowing overlaps

For each active node, the contribution of the corresponding alternating
block to the rank is at most two. Subtracting this from the dimension of
the generated algebra gives the classical rank expression.
-/
namespace Seaweed.Standard
open Family Module

theorem independent_le_index (K : Type) [Field K] [CharZero K]
    (X : Family) (r : ℕ) (hr : X.startsAt ≤ r) (p : Pair r)
    (ha : IndependentRow X r p.1) (hb : IndependentRow X r p.2) :
    Family.index K X r p ≤ Family.lieIndex (family K) X r p := by
  have h := (dim_generators_le K X r hr p).trans (independent_dimension_le K X r hr p ha hb)
  rw [← rank_independent K X r hr p ha hb] at h
  exact Nat.le_of_add_le_add_right h

end Seaweed.Standard
