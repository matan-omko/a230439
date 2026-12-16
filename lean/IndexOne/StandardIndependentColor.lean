import IndexOne.StandardIndependentLower

/-!
# All Frobenius pairs of independent rows

Independence within each row is enough. If the actual matrix algebra
is Frobenius, the lower bound makes the two spans complementary. A root
selected on both sides would give a nonzero vector in their intersection.
-/
namespace Seaweed.Standard
open Family
noncomputable section

variable (K : Type) [Field K] [CharZero K] (X : Family) (r : ℕ) (hr : X.startsAt ≤ r)
include hr

theorem independent_frobenius_separated (p : Pair r) :
    (IndependentRow X r p.1 ∧ IndependentRow X r p.2) ∧ Family.frobenius (family K) X r p ↔
      Separated X r p ∧ Family.frobenius (family K) X r p := by
  constructor
  · rintro ⟨⟨ha,hb⟩,hf⟩
    have hz : X.lieIndex (family K) r p = 0 := (Kirillov.index_zero_iff ..).mpr hf
    have h := Nat.eq_zero_of_le_zero ((independent_le_index K X r hr p ha hb).trans_eq hz)
    rw [Family.complementary,simple_span K X r hr p.1 ha,simple_span K X r hr p.2 hb] at h
    refine ⟨⟨ha,hb,?_⟩,hf⟩
    intro i hi
    by_contra hn
    have hj : p.2 i = false := Bool.eq_false_iff.mpr hn
    exact (simple_independent K X r hr).ne_zero i
      (Submodule.disjoint_def.mp h.disjoint _ (Submodule.subset_span ⟨i,hi,rfl⟩)
        (Submodule.subset_span ⟨i,hj,rfl⟩))
  · rintro ⟨⟨ha,hb,_⟩,hf⟩
    exact ⟨⟨ha,hb⟩,hf⟩

theorem independent_frobenius_iff_color (p : Pair r) :
    (IndependentRow X r p.1 ∧ IndependentRow X r p.2) ∧ Family.frobenius (family K) X r p ↔
      ProperColoring X r p.1 ∧ p.2 = fun i => !(p.1 i) :=
  (independent_frobenius_separated K X r hr p).trans (separated_frobenius_iff K X r hr p)

theorem independent_frobenius_count :
    Nat.card {p : Pair r // (IndependentRow X r p.1 ∧ IndependentRow X r p.2) ∧
      Family.frobenius (family K) X r p} =
      if r = 0 then 1 else if X = .D ∧ r = 2 then 4 else 2 := by
  rw [← separated_frobenius_count K X r hr]
  exact Nat.card_congr (Equiv.subtypeEquivRight (independent_frobenius_separated K X r hr))

end
end Seaweed.Standard
