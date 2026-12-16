import IndexOne.StandardSimplePos

/-!
# Commutation at distinct simple roots

Opposite signs commute for distinct simple roots. With like signs it is
enough to exclude edges of the Dynkin diagram. At the D fork the two
matrix products are equal even though both can be nonzero.
-/
namespace Seaweed.Standard
open Family Matrix
variable (K : Type) [Field K] (X : Family) (r : ℕ)

set_option maxHeartbeats 3200000 in
private theorem mixed_lt (hr : X.startsAt ≤ r) (i j : Fin r) (hlt : i < j) :
    positive K X r i * (positive K X r j)ᵀ = (positive K X r j)ᵀ * positive K X r i := by
  have hi : i.val + 1 ≠ r := by omega
  cases X
  · simp (disch := first | omega | simp only [size]; omega) [positive,unit_transpose,unit_mul_unit,if_neg]
  · simp (disch := first | omega | simp only [size]; omega) [positive,transpose_sub,unit_transpose,mul_sub,sub_mul,
      unit_mul_unit,mirror,if_neg]
  · by_cases hj : j.val + 1 = r <;>
      simp (disch := first | omega | simp only [size]; omega) [positive,hi,hj,transpose_sub,unit_transpose,mul_sub,sub_mul,
        unit_mul_unit,mirror,if_neg]
  · simp only [startsAt] at hr
    by_cases hj : j.val + 1 = r
    · by_cases hij : i.val + 1 = j.val
      · have he : i.val = r-2 := by omega
        have hf : j.val = r-1 := by omega
        simp (disch := first | omega | simp only [size]; omega) [positive,hi,hj,transpose_sub,unit_transpose,mul_sub,sub_mul,
          unit_mul_unit,mirror,he,hf,if_pos,if_neg]
        have heq : r - 2 + 1 = r - 1 := by omega
        rw [heq]
      · simp (disch := first | omega | simp only [size]; omega) [positive,hi,hj,transpose_sub,unit_transpose,mul_sub,sub_mul,
          unit_mul_unit,mirror,if_neg]
    · simp (disch := first | omega | simp only [size]; omega) [positive,hi,hj,transpose_sub,unit_transpose,mul_sub,sub_mul,
        unit_mul_unit,mirror,if_neg]

theorem positive_negative_commute (hr : X.startsAt ≤ r) (i j : Fin r) (hne : i ≠ j) :
    ⁅positive K X r i,(positive K X r j)ᵀ⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket,sub_eq_zero]
  rcases lt_or_gt_of_ne hne with h | h
  · exact mixed_lt K X r hr i j h
  · simpa only [transpose_mul,transpose_transpose] using
      congrArg Matrix.transpose (mixed_lt K X r hr j i h)

set_option maxHeartbeats 3200000 in
private theorem simple_lt (hr : X.startsAt ≤ r) (i j : Fin r) (hlt : i < j)
    (hn : ¬adjacent X r i j) :
    positive K X r i * positive K X r j = positive K X r j * positive K X r i := by
  have hi : i.val + 1 ≠ r := by omega
  cases X <;> simp [adjacent] at hn
  · simp (disch := first | omega | simp only [size]; omega) [positive,unit_mul_unit,if_neg]
  · simp (disch := first | omega | simp only [size]; omega) [positive,mul_sub,sub_mul,
      unit_mul_unit,mirror,if_neg]
  · by_cases hj : j.val + 1 = r <;>
      simp (disch := first | omega | simp only [size]; omega) [positive,hi,hj,mul_sub,sub_mul,
        unit_mul_unit,mirror,if_neg]
  · simp only [startsAt] at hr
    by_cases hj : j.val + 1 = r
    · by_cases hij : i.val + 1 = j.val
      · have he : i.val = r-2 := by omega
        have hf : j.val = r-1 := by omega
        simp (disch := first | omega | simp only [size]; omega) [positive,hi,hj,mul_sub,sub_mul,
          unit_mul_unit,mirror,he,hf,if_pos,if_neg]
      · simp (disch := first | omega | simp only [size]; omega) [positive,hi,hj,mul_sub,sub_mul,
          unit_mul_unit,mirror,if_neg]
    · simp (disch := first | omega | simp only [size]; omega) [positive,hi,hj,mul_sub,sub_mul,
        unit_mul_unit,mirror,if_neg]

theorem positive_commute (hr : X.startsAt ≤ r) (i j : Fin r) (hne : i ≠ j)
    (hn : ¬adjacent X r i j) :
    ⁅positive K X r i,positive K X r j⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, sub_eq_zero]
  rcases lt_or_gt_of_ne hne with h | h
  · exact simple_lt K X r hr i j h hn
  · exact (simple_lt K X r hr j i h (mt (adjacent_symm X r j i).mp hn)).symm

theorem negative_commute (hr : X.startsAt ≤ r) (i j : Fin r) (hne : i ≠ j)
    (hn : ¬adjacent X r i j) :
    ⁅(positive K X r i)ᵀ,(positive K X r j)ᵀ⁆ = 0 := by
  have hp := positive_commute K X r hr i j hne hn
  rw [LieRing.of_associative_ring_bracket,sub_eq_zero] at hp ⊢
  simpa only [transpose_mul] using congrArg Matrix.transpose hp.symm

end Seaweed.Standard
