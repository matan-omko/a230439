import IndexOne.StandardColorFrobenius
import IndexOne.SimpleCascadeABC
import IndexOne.SimpleCascadeD

/-!
# Agreement of the matrix and root indices for separated pairs
-/
noncomputable section
namespace Seaweed.Standard
open Module Family Seaweed.Classical

variable (K : Type) [Field K] (X : Family) (r : ℕ) (hr : X.startsAt ≤ r)
  (p : Pair r)

include hr in
theorem simple_literals (a : Composition (r+1)) (ha : IndependentRow X r a) :
    CascadeLimit.literal K X r a = simpleRoot K X r '' {i | a i = false} := by
  by_cases h : X = .D
  · subst X; exact simple_cascade_D K hr a ha
  · exact simpleCascadeABC K a h hr ha

include hr in
theorem simple_span (a : Composition (r+1)) (ha : IndependentRow X r a) :
    X.spans K r a = Submodule.span K (simpleRoot K X r '' {i | a i = false}) := by
  rw [← CascadeLimit.literal_span, simple_literals K X r hr a ha]

variable [CharZero K]

include hr in
theorem rank_separated (sep : Separated X r p) :
    X.index K r p = shared r p := by
  let S : Set (Fin r) := {i | p.1 i = false}
  let T : Set (Fin r) := {i | p.2 i = false}
  have hd : Disjoint S T := Set.disjoint_left.mpr fun i hi hj =>
    by have e := (sep.2.2 i hi).symm.trans hj; contradiction
  have h : Nat.card ↥(S ∪ T) = Nat.card S + Nat.card T := by
    simpa only [Set.Nat.card_coe_set_eq] using Set.ncard_union_eq hd
  rw [← inactive_eq_shared]
  change X.index K r p = r - Nat.card ↥(S ∪ T)
  unfold Family.index
  dsimp only
  rw [simple_span K X r hr p.1 sep.1, simple_span K X r hr p.2 sep.2.1,
    ← Submodule.span_union,← Set.image_union, simple_dimension K X r hr S,
    simple_dimension K X r hr T, simple_dimension K X r hr (S ∪ T)]
  omega

include hr in
theorem lieIndex_separated (sep : Separated X r p) :
    Family.lieIndex (family K) X r p = X.index K r p :=
  (index_separated K X r hr p sep).trans (rank_separated K X r hr p sep).symm

include hr in
theorem frobenius_iff_separated (sep : Separated X r p) :
    Family.frobenius (family K) X r p ↔ Exec.test X r p = true := by
  rw [Family.frobenius,← Kirillov.index_zero_iff, Family.executable K X r hr,
    ← lieIndex_separated K X r hr p sep]
  rfl

end Seaweed.Standard
