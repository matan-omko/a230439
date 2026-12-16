import IndexOne.LineDoubleBase

/-! # Reading the Cartan coordinates of a matrix in type A -/
namespace Seaweed.Standard.Line
open Seaweed.Classical Module

variable (K : Type) [Field K] {r : ℕ}

theorem readH_basis (m : Mat K .A r) (i : Fin r) :
    readH K m (Pi.basisFun K (Fin r) i) = m i.castSucc i.castSucc := by
  have he (j : Fin r) : coord K r j.val (Pi.basisFun K (Fin r) i) =
      if j = i then 1 else 0 := by
    simp [coord,j.isLt,Cascade.Atom.form,Pi.basisFun_apply,Pi.single_apply]
  simp only [readH,LinearMap.sum_apply,LinearMap.smul_apply,he]
  simp

theorem readH_add (m n : Mat K .A r) : readH K (m + n) = readH K m + readH K n := by
  simp only [readH,Matrix.add_apply,add_smul,Finset.sum_add_distrib]

theorem readH_smul (c : K) (m : Mat K .A r) : readH K (c • m) = c • readH K m := by
  simp only [readH,Matrix.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

/-- Reconstruct every diagonal entry, using trace zero for the final one. -/
theorem entry_readH (m : Mat K .A r) (ht : Matrix.trace m = 0) (i : V r) :
    entry K (readH K m) i = m i i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change ∑ i : Fin (r+1), m i i = 0 at ht
    rw [Fin.sum_univ_castSucc] at ht
    simp only [entry,Fin.val_last,lt_self_iff_false,dif_neg,not_false_eq_true,readH_basis]
    exact neg_eq_of_add_eq_zero_right ht
  · rw [entry,dif_pos (show j.castSucc.val < r from j.isLt)]
    exact readH_basis K m j

end Seaweed.Standard.Line
