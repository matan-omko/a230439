import IndexOne.LieTransportBase

/-! # Exponentials on a vector killed by the third power -/
namespace Seaweed.LieDeriv
open Module NormedSpace

variable {K D : Type*} [RCLike K] [NormedAddCommGroup D] [NormedSpace K D]
  [FiniteDimensional K D]

/-- Truncation on a single vector does not require global nilpotence. -/
theorem expEnd_nil3 (A : End K D) (v : D) (h : A (A (A v)) = 0) :
    expEnd A v = v + A v + (2 : K)⁻¹ • A (A v) := by
  letI := FiniteDimensional.complete K D
  let B := End.toContinuousLinearMap (𝕜 := K) D A
  let E : (D →L[K] D) →L[K] D := ContinuousLinearMap.apply K D v
  have hz : (B ^ 3) v = 0 := by
    simp only [pow_succ, pow_zero, one_mul, ContinuousLinearMap.mul_apply]
    exact h
  change E (exp K B) = _
  rw [exp_eq_tsum, E.map_tsum (expSeries_summable' B), tsum_eq_sum (s := Finset.range 3)]
  · simp [Finset.sum_range_succ, Nat.factorial, E, pow_two, ContinuousLinearMap.mul_apply]
    rfl
  · intro n hn
    have hl : 3 ≤ n := Nat.le_of_not_lt (mt Finset.mem_range.mpr hn)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [map_smul, add_comm, pow_add]
    change _ • (B ^ m * B ^ 3) v = 0
    rw [ContinuousLinearMap.mul_apply, hz, map_zero, smul_zero]

end Seaweed.LieDeriv
