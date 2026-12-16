import IndexOne.LineRead

/-!
# Cartan matrices and their action in the doubled type A model

The diagonal matrix attached to a functional has the omitted entry
chosen to make the trace zero. It belongs to every standard seaweed.
-/
noncomputable section
namespace Seaweed.Standard.Line
open Family Module
variable (K : Type) [Field K] {r : ℕ}

theorem hm_sum (z : H K r) :
    hm K z = ∑ k : Fin r, z (Pi.basisFun K (Fin r) k) • diagonal K .A r k := by
  ext i j
  change V r at i j
  by_cases h : i = j
  · subst j
    rw [hm,Matrix.diagonal_apply_eq,Matrix.sum_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have hne (k : Fin r) : r ≠ k.val := k.isLt.ne'
      simp [entry,diagonal,unit,hne,Matrix.smul_apply]
    · have he (l : Fin r) : diagonal K .A r l k.castSucc k.castSucc = if k = l then 1 else 0 :=
        diagonal_pivot K .A r k l
      simp [entry,k.isLt,Matrix.smul_apply,he]
  · rw [hm, Matrix.diagonal_apply_ne _ h,Matrix.sum_apply]
    simp [Matrix.smul_apply,diagonal_off K .A r _ i j h]

theorem hm_mem (p : Pair r) (z : H K r) : hm K z ∈ algebra K .A r p := by
  rw [hm_sum]
  exact (algebra K .A r p).toSubmodule.sum_mem fun k _ =>
    (algebra K .A r p).toSubmodule.smul_mem _ (diagonal_mem K .A r p k)

theorem hm_zero (r : ℕ) : hm K (0 : H K r) = 0 := by simp [hm_sum]

theorem readH_hm (z : H K r) : readH K (hm K z) = z := by
  apply (Pi.basisFun K (Fin r)).ext
  intro i
  rw [readH_basis,hm,Matrix.diagonal_apply_eq,entry]
  exact dif_pos i.isLt

theorem hm_comm (u v : H K r) : ⁅hm K u,hm K v⁆ = 0 := by
  rw [Ring.lie_def,hm,hm,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,
    sub_eq_zero]
  exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

theorem hm_atom (u : H K r) (i j : V r) :
    ⁅hm K u,atom K i j⁆ = (entry K u i - entry K u j) • atom K i j := by
  rw [Ring.lie_def,hm]
  ext a b
  change V r at a b
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,
    smul_eq_mul,atom,unit,Matrix.of_apply]
  split
  · rename_i h
    rw [Fin.ext h.1,Fin.ext h.2,mul_one,one_mul,mul_one]
  · simp

def liftH (a : Row r) (u : H K r) : Levi K a := ⟨hm K u,hm_mem K (a,a) u⟩

theorem readAll_lift (p : Pair r) (u v : H K r) :
    readAll K p (liftH K p.1 u,liftH K p.2 v) = ((u,v),0) := by
  refine Prod.ext (Prod.ext (readH_hm K u) (readH_hm K v)) (Prod.ext ?_ ?_)
  · funext x
    rcases x with x|x
    · exact Matrix.diagonal_apply_ne (entry K u) x.property.1.ne
    · exact Matrix.diagonal_apply_ne (entry K v) x.property.1.ne'
  · funext x
    rcases x with x|x
    · exact Matrix.diagonal_apply_ne (entry K u) x.property.1.ne'
    · exact Matrix.diagonal_apply_ne (entry K v) x.property.1.ne

end Seaweed.Standard.Line
end
