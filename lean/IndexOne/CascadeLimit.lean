import IndexOne.CascadeLimitBlocks
import IndexOne.CascadeLimitRank
import IndexOne.Kirillov

/-!
# A weighted cascade functional gives an upper bound on the Lie index

The parameter is the reciprocal of the usual height scaling. We multiply
both input vectors by their powers of the parameter. A bracket component
of lower degree then has positive exponent and disappears at zero. The
entrywise calculation uses the actual Lie bracket. Polynomial rank
specialization supplies a nonzero parameter over any infinite field.
-/
namespace Seaweed.CascadeLimit
open Module Matrix Polynomial
noncomputable section
variable {K L I A : Type} [Field K] [LieRing L] [LieAlgebra K L]
variable (b : Basis I K L) (d : I → ℕ) (a : A → I)

/-- Structure constant along the selected basis vector indexed by z. -/
def coeff (i j : I) (z : A) := b.repr ⁅b i,b j⁆ (a z)

/-- Only components selected by the functional need satisfy the degree bound. -/
def Filtered : Prop :=
  ∀ i j z, coeff b a i j z ≠ 0 → d (a z) ≤ d i + d j

variable [Fintype A]

/-- Sum of the selected bracket components of exactly the input degree. -/
def initial : Matrix I I K :=
  Matrix.of fun i j => ∑ z, if d (a z) = d i + d j then coeff b a i j z else 0

def weighted (t : K) : Dual K L :=
  ∑ z, (t ^ d (a z))⁻¹ • b.coord (a z)

def pencil : Matrix I I K[X] :=
  Matrix.of fun i j => ∑ z, C (coeff b a i j z) * X ^ (d i + d j - d (a z))

private theorem pencil_entry (t : K) (i j : I) :
    ((pencil b d a).map (evalRingHom t)) i j =
      ∑ z, coeff b a i j z * t ^ (d i + d j - d (a z)) := by
  change eval t (∑ z, C (coeff b a i j z) * X ^ (d i + d j - d (a z))) = _
  simp only [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]

theorem pencil_zero (h : Filtered b d a) :
    (pencil b d a).map (evalRingHom 0) = initial b d a := by
  ext i j
  rw [pencil_entry,initial,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : coeff b a i j z = 0
  · simp [hz]
  rcases lt_or_eq_of_le (h i j z hz) with hd|hd
  · rw [if_neg hd.ne,zero_pow (by omega),mul_zero]
  · simp [hd]

variable [Fintype I]

/-- At nonzero parameters the polynomial matrix is the rescaled Kirillov form. -/
theorem pencil_nonzero [DecidableEq I] (h : Filtered b d a) {t : K} (ht : t ≠ 0) :
    (pencil b d a).map (evalRingHom t) =
      diagonal (fun i => t ^ d i) *
      (LinearMap.toMatrix b b.dualBasis (Kirillov.form (weighted b d a t)))ᵀ *
      diagonal (fun i => t ^ d i) := by
  ext i j
  rw [pencil_entry,mul_diagonal,diagonal_mul,transpose_apply,LinearMap.toMatrix_apply,
    Basis.dualBasis_repr,Kirillov.form_apply,weighted,LinearMap.sum_apply,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [LinearMap.smul_apply,smul_eq_mul,Basis.coord_apply]
  change _ = t ^ d i * ((t ^ d (a z))⁻¹ * coeff b a i j z) * t ^ d j
  by_cases hz : coeff b a i j z = 0
  · simp [hz]
  rw [pow_sub₀ t ht (h i j z hz),pow_add]
  ac_rfl

variable [Infinite K] [FiniteDimensional K L]

/-- The bound is attained or improved by a member of the explicit family. -/
theorem exists_weighted (h : Filtered b d a) :
    ∃ t : K, t ≠ 0 ∧
      finrank K (Kirillov.stabilizer (weighted b d a t)) + (initial b d a).rank ≤
        Fintype.card I := by
  classical
  obtain ⟨t,ht,hr⟩ := rank_specialize (pencil b d a)
  rw [pencil_zero b d a h,pencil_nonzero b d a h ht] at hr
  have he := hr.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  rw [Matrix.rank_transpose,Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix b b.dualBasis _) b.dualBasis b,
    Matrix.toLin_toMatrix] at he
  refine ⟨t,ht,?_⟩
  rw [Kirillov.stabilizer, Nat.add_comm,← finrank_eq_card_basis b,
    ← (Kirillov.form (weighted b d a t)).finrank_range_add_finrank_ker]
  exact Nat.add_le_add_right he _

theorem index_bound (h : Filtered b d a) :
    Kirillov.index K L + (initial b d a).rank ≤ Fintype.card I := by
  obtain ⟨t,_,ht⟩ := exists_weighted b d a h
  exact (Nat.add_le_add_right (Kirillov.index_le _) _).trans ht

variable {H S O : Type} [Fintype H] [Fintype S] [Fintype O] [DecidableEq O]

/-- The labels of the signed cascade inside a Cartan / cascade / remainder basis. -/
def pick (c : S) : H ⊕ S ⊕ O := .inr (.inl c)

/-- Only the top-degree bracket coefficients enter the bound. -/
theorem index_upper (e : Basis (H ⊕ S ⊕ O) K L) (degree : H ⊕ S ⊕ O → ℕ)
    (B : Matrix H S K) (σ : Equiv.Perm O) (w : O → K)
    (hw : ∀ u, w u ≠ 0) (hf : Filtered e degree pick)
    (he : initial e degree pick = blocks B σ w) :
    Kirillov.index K L ≤ Fintype.card H + Fintype.card S - 2 * B.rank := by
  have hr := blocks_rank B σ w hw
  have hi := index_bound e degree pick hf
  rw [he,Fintype.card_sum,Fintype.card_sum] at hi
  omega

end
end Seaweed.CascadeLimit
