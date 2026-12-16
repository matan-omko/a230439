import IndexOne.StandardColorCount
import IndexOne.StandardSeparated

/-!
# Counting the separated Frobenius matrix seaweeds

This count applies to the pairs in which the selections are disjoint
and each row selects an independent set in the Dynkin diagram.
-/
namespace Seaweed.Standard
open Family
noncomputable section

theorem shared_zero_iff_active (r : ℕ) (p : Pair r) :
    shared r p = 0 ↔ active r p = Set.univ := by
  rw [shared,Fintype.card_eq_zero_iff,isEmpty_subtype,Set.eq_univ_iff_forall]
  apply forall_congr'
  intro i
  change ¬ (p.1 i = true ∧ p.2 i = true) ↔ p.1 i = false ∨ p.2 i = false
  cases p.1 i <;> cases p.2 i <;> decide

variable (K : Type) [Field K] [CharZero K] (X : Family) (r : ℕ) (hr : X.startsAt ≤ r)
include hr

theorem separated_frobenius (p : Pair r) (hp : Separated X r p) :
    Family.frobenius (family K) X r p ↔ active r p = Set.univ := by
  rw [Family.frobenius,← Kirillov.index_zero_iff]
  change Family.lieIndex (family K) X r p = 0 ↔ _
  rw [index_separated K X r hr p hp,shared_zero_iff_active]

theorem separated_frobenius_iff (p : Pair r) :
    Separated X r p ∧ Family.frobenius (family K) X r p ↔
      ProperColoring X r p.1 ∧ p.2 = fun i => !(p.1 i) := by
  rw [← separated_all_iff]
  exact and_congr_right (separated_frobenius K X r hr p)

theorem separated_frobenius_count :
    Nat.card {p : Pair r // Separated X r p ∧ Family.frobenius (family K) X r p} =
      if r = 0 then 1 else if X = .D ∧ r = 2 then 4 else 2 := by
  rw [← color_count X r hr]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p =>
    and_congr_right (separated_frobenius K X r hr p))

end
end Seaweed.Standard
