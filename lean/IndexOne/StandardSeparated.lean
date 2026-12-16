import IndexOne.StandardActive
import IndexOne.StandardSimple
import IndexOne.StandardCenterExact
import IndexOne.AffineSpan
import IndexOne.StandardColor

/-!
# An unconditional matrix-index formula in all four families

On either row, suppose the selected nodes are pairwise nonadjacent,
and the two rows have disjoint selections. The actual Lie index is
then exactly the number of nodes selected by neither row.
-/
noncomputable section
namespace Seaweed.Standard
open Module Family Matrix
variable (K : Type) [Field K] (X : Family) (r : ℕ) (hr : X.startsAt ≤ r) (p : Pair r)

include hr in
theorem chosen_ne (s : active r p) : chosen K X r p s ≠ 0 := by
  have h := positive_ne_zero K X r hr s
  unfold chosen
  split
  · intro he
    apply h
    simpa using congrArg Matrix.transpose he
  · exact h

include hr in
theorem chosen_commute (sep : Separated X r p) (s t : active r p) :
    ⁅chosen K X r p s,chosen K X r p t⁆ = 0 := by
  by_cases he : s = t
  · rw [he,lie_self]
  have hn : s.val ≠ t.val := fun h => he (Subtype.ext h)
  unfold chosen
  cases hs : p.1 s.val <;> cases ht : p.1 t.val
  · exact positive_commute K X r hr _ _ hn (sep.1 _ _ hs ht)
  · exact positive_negative_commute K X r hr _ _ hn
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [← lie_skew,positive_negative_commute K X r hr _ _ hn.symm,neg_zero]
  · exact negative_commute K X r hr _ _ hn (sep.2.1 _ _ (other_bit s hs) (other_bit t ht))

variable [CharZero K]
include hr in
theorem index_separated (sep : Separated X r p) :
    Family.lieIndex (family K) X r p = shared r p := by
  classical
  obtain ⟨h,hi,hs,hw⟩ := cartan_coordinates K X r hr
  let a : active r p ↪ Fin r := ⟨Subtype.val,Subtype.val_injective⟩
  have hh (u : Fin r → K) : h (orient K p u) ∈ cartanSpan K X r :=
    hs ▸ LinearMap.mem_range_self h _
  rw [index_realization,span_active K sep h hs, ← inactive_eq_shared,Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fin] using
    Kirillov.index_affine_span (h.comp (orient K p).toLinearMap) (chosen K X r p) a
      (hi.comp (orient K p).injective) (chosen_ne K X r hr p)
      (fun u s => chosen_action K s h hs hw u)
      (fun u v => span_commute K X r _ _ (hh u) (hh v))
      (chosen_commute K X r hr p sep)

include hr in
theorem color_index : Family.lieIndex (family K) X r (colorPair X r) = 0 := by
  rw [index_separated K X r hr _ (color_separated X r), ← inactive_eq_shared, color_all]
  simp

include hr in
theorem color_frobenius : Family.frobenius (family K) X r (colorPair X r) :=
  (Kirillov.index_zero_iff K _).mp (color_index K X r hr)

end Seaweed.Standard
