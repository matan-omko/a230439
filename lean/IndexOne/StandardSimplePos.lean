import IndexOne.StandardSimpleBase

/-!
# Nonvanishing of the concrete classical simple-root matrices

The unit multiplication rule retains the index bound. This includes
small ranks and the two commuting roots at the fork of D.
-/
namespace Seaweed.Standard
open Family Matrix
variable (K : Type) [Field K] (X : Family) (r : ℕ)

theorem unit_transpose (a b : ℕ) : (unit K X r a b)ᵀ = unit K X r b a := by
  ext i j
  simp [unit,and_comm]

theorem unit_mul_unit (a b c d : ℕ) :
    unit K X r a b * unit K X r c d =
      if b = c ∧ b < size X r then unit K X r a d else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  split
  next h =>
    obtain ⟨rfl,hb⟩ := h
    rw [Finset.sum_eq_single_of_mem (⟨b,hb⟩ : Fin (size X r)) (Finset.mem_univ _)]
    · by_cases hc : i.val = a <;> simp [unit,hc]
    · intro k _ hk
      have hn : k.val ≠ b := fun he => hk (Fin.ext he)
      simp [unit,hn]
  next h =>
    rw [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hb : k.val = b
    · have hn : k.val ≠ c := fun he => h ⟨hb.symm.trans he,hb ▸ k.isLt⟩
      simp [unit,hn]
    · simp [unit,hb]

theorem positive_ne_zero (hr : X.startsAt ≤ r) (i : Fin r) :
    positive K X r i ≠ 0 := by
  have hi : i.val < size X r := by cases X <;> simp [size] <;> omega
  have hj : i.val + 1 < size X r := by cases X <;> simp [size] <;> omega
  have hk : r - 2 < size X r := by cases X <;> simp [size] <;> omega
  let a : Fin (size X r) := ⟨if X = .D ∧ i.val + 1 = r then r-2 else i.val,
    by split <;> assumption⟩
  let b : Fin (size X r) := ⟨i.val + 1, hj⟩
  have hp : positive K X r i a b = 1 := by
    by_cases he : i.val + 1 = r <;> cases X <;> simp only [startsAt] at hr <;>
      simp (disch := omega) [positive,unit,a,b,mirror,size,he,if_pos,if_neg]
  intro hz
  rw [hz,Matrix.zero_apply] at hp
  exact zero_ne_one hp

end Seaweed.Standard
