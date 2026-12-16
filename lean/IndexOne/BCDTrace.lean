import IndexOne.BCDCartan
import IndexOne.BCDFrameBase
import IndexOne.BCDLagrangian

/-! # Matrix trace in the two Cartan blocks

Each coordinate has a distinct reflected partner, so the ordinary
matrix trace induces twice the coordinate pairing.
-/
noncomputable section
namespace Seaweed.Standard.Fold
open Module Family Matrix

variable (K : Type) [RCLike K] (X : Family) (hx : X ≠ .A) {r : ℕ}

private theorem trace_unit (i : ℕ) (hi : i < size X r) :
    (unit K X r i i).trace = 1 := by
  rw [Matrix.trace, Finset.sum_eq_single_of_mem (⟨i,hi⟩ : Fin (size X r)) (Finset.mem_univ _)]
  · simp [unit]
  · intro j _ hj
    have hn : j.val ≠ i := fun he => hj (Fin.ext he)
    simp [unit, hn]

include hx in
theorem trace_diagonal_mul (i j : Fin r) :
    (diagonal K X r i * diagonal K X r j).trace = if i = j then 2 else 0 := by
  have hs : 2*r ≤ size X r := by cases X <;> simp_all [size]
  by_cases h : i = j
  · subst j
    simp (disch := omega) [diagonal, hx, sub_mul, mul_sub, unit_mul_unit, mirror,
      if_pos, if_neg, trace_unit, one_add_one_eq_two]
  · simp (disch := omega) [diagonal, hx, sub_mul, mul_sub, unit_mul_unit, mirror, if_neg]

include hx in
theorem hm_trace (u v : H K r) :
    (hm K X u * hm K X v).trace = 2 * cartPair K r u v := by
  change _ = 2 * ∑ i : Fin r, readVec K u i * readVec K v i
  simp only [hm, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_diagonal_mul K X hx]
  apply Finset.sum_congr rfl
  intro i _
  simp [readVec]
  ring

variable (hr : X.startsAt ≤ r) (p : Pair r)

theorem trace_cartan (x y : H K r × H K r) :
    doubleTrace K X p ((coords K X hx hr p).symm (x,0)) ((coords K X hx hr p).symm (y,0)) =
    2 * (cartPair K r x.1 y.1 - cartPair K r x.2 y.2) := by
  rcases x with ⟨u,v⟩
  rcases y with ⟨s,t⟩
  rw [doubleTrace_apply, cartan_fst, cartan_fst, cartan_snd, cartan_snd,
    hm_trace K X hx, hm_trace K X hx, mul_sub]

theorem trace_sym (x y : Both K X p) :
    doubleTrace K X p x y = doubleTrace K X p y x := by
  rw [doubleTrace_apply, doubleTrace_apply,
    Matrix.trace_mul_comm x.1.val, Matrix.trace_mul_comm x.2.val]

end Seaweed.Standard.Fold
