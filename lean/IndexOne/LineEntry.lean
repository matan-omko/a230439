import IndexOne.LineDoubleBase

/-! # Trace-zero coordinates of a type A root -/
namespace Seaweed.Standard.Line
open Seaweed.Classical

variable (K : Type) [Field K] {r : ℕ}

/-- The extra coordinate cancels the trace of the first r coordinates. -/
theorem sum_entry (z : H K r) : ∑ i : V r, entry K z i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [entry]

private theorem eval_coord (i : Fin r) (j : V r) :
    coord K r j.val (Pi.basisFun K (Fin r) i) = if i.castSucc = j then 1 else 0 := by
  refine Fin.lastCases ?_ (fun t => ?_) j
  · rw [if_neg (Fin.castSucc_ne_last i)]
    simp [coord]
  · simp [coord,t.isLt,Cascade.Atom.form,Pi.basisFun_apply,Pi.single_apply,eq_comm]

/-- Each difference root has the expected entries, including at the last vertex. -/
theorem entry_root (i j t : V r) :
    entry K (root K i j) t = (if t = i then 1 else 0) - (if t = j then 1 else 0) := by
  have h (k : Fin r) : entry K (root K i j) k.castSucc =
      (if k.castSucc = i then 1 else 0) - (if k.castSucc = j then 1 else 0) := by
    rw [entry,dif_pos (show k.castSucc.val < r from k.isLt)]
    change root K i j (Pi.basisFun K (Fin r) k) = _
    rw [root,LinearMap.sub_apply,eval_coord,eval_coord]
  refine Fin.lastCases ?_ h t
  have h₁ := sum_entry K (root K i j)
  have h₂ : ∑ u : V r, ((if u = i then (1:K) else 0) - (if u = j then 1 else 0)) = 0 := by
    simp [Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc] at h₁ h₂
  simp only [h] at h₁
  exact add_left_cancel (h₁.trans h₂.symm)

end Seaweed.Standard.Line
