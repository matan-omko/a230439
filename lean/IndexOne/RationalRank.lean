import IndexOne.CascadeLimitRank

/-!
# Descent of the maximum rank of a rational linear matrix

First replace one variable at a time by a rational number. A nonvanishing
compressed determinant in one variable cannot vanish at every rational
point of a characteristic-zero field. For the final rational matrix the
factorization through its column space bounds the rank after extension of
scalars by its rational rank.
-/
namespace Seaweed.Kirillov
open Module Matrix Polynomial
noncomputable section
variable {I J F K : Type} [Fintype I] [Fintype J] [Field F] [Field K]

omit [Fintype I] in
private theorem rank_factor (A : Matrix I J F) :
    ∃ (B : Matrix I (Fin A.rank) F) (D : Matrix (Fin A.rank) J F), B * D = A := by
  classical
  let T := A.mulVecLin
  let e : LinearMap.range T ≃ₗ[F] (Fin A.rank → F) :=
    (Module.finBasis F (LinearMap.range T)).equivFun
  let U := (LinearMap.range T).subtype.comp e.symm.toLinearMap
  let V := e.toLinearMap.comp T.rangeRestrict
  have he : U.comp V = T := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (T.rangeRestrict x))).val = T x
    rw [e.symm_apply_apply]
    rfl
  exact ⟨LinearMap.toMatrix' U, LinearMap.toMatrix' V, by
    rw [← LinearMap.toMatrix'_comp,he,show T = Matrix.toLin' A from rfl,
      LinearMap.toMatrix'_toLin']⟩

omit [Fintype I] in
/-- A factorization with inner dimension equal to the rank is preserved
by any field homomorphism. -/
theorem rank_map_le (f : F →+* K) (A : Matrix I J F) : (A.map f).rank ≤ A.rank := by
  obtain ⟨B,D,h⟩ := rank_factor A
  conv_lhs => rw [← h,Matrix.map_mul]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq
    (Fintype.card_fin _))

variable [CharZero K]

private theorem rational_nonzero (p : K[X]) (t : K) (h : p.eval t ≠ 0) :
    ∃ q : ℚ, p.eval (q : K) ≠ 0 := by
  by_contra! hz
  have hi : (Set.range fun q : ℚ => (q : K)).Infinite :=
    Set.infinite_range_of_injective Rat.cast_injective
  have he : p = 0 :=
    p.eq_zero_of_infinite_isRoot (hi.mono (by rintro _ ⟨q,rfl⟩; exact hz q))
  exact h (by rw [he,eval_zero])

/-- A rational specialization with at least the rank at a prescribed point. -/
theorem rational_specialize (P : Matrix I J K[X]) (t : K) :
    ∃ q : ℚ, (P.map (evalRingHom t)).rank ≤ (P.map (evalRingHom (q : K))).rank := by
  obtain ⟨M,N,h⟩ := CascadeLimit.compress (P.map (evalRingHom t))
  let p := (M.map C * P * N.map C).det
  have he (s : K) : p.eval s = (M * P.map (evalRingHom s) * N).det := by
    change evalRingHom s p = _
    have hM : (M.map C).map (evalRingHom s) = M := by ext; exact eval_C
    have hN : (N.map C).map (evalRingHom s) = N := by ext; exact eval_C
    simp only [p,RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hM,hN]
  obtain ⟨q,hq⟩ := rational_nonzero p t (by rwa [he])
  rw [he] at hq
  have hr := Matrix.rank_of_isUnit _
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq))
  rw [Fintype.card_fin] at hr
  exact ⟨q,hr.symm.le.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))⟩

private def pencil (c : I → I → I → ℚ) (x : I → K) : Matrix I I K :=
  Matrix.of fun i j => ∑ t, (c i j t : K) * x t

private theorem replace_one [DecidableEq I] (c : I → I → I → ℚ) (x : I → K) (k : I) :
    ∃ q : ℚ, (pencil c x).rank ≤ (pencil c (Function.update x k (q : K))).rank := by
  let P : Matrix I I K[X] := Matrix.of fun i j =>
    ∑ t, C (c i j t : K) * (if t = k then X else C (x t))
  have he (s : K) : P.map (evalRingHom s) = pencil c (Function.update x k s) := by
    ext i j
    simp only [P,pencil,Matrix.map_apply,Matrix.of_apply,Polynomial.coe_evalRingHom,
      eval_finset_sum,eval_mul,eval_C,Function.update_apply]
    apply Finset.sum_congr rfl
    intro t _
    split <;> simp
  obtain ⟨q,hq⟩ := rational_specialize P (x k)
  rw [he,he,Function.update_eq_self] at hq
  exact ⟨q,hq⟩

private theorem replace_many (c : I → I → I → ℚ) (x : I → K) (s : Finset I) :
    ∃ z : I → K, (pencil c x).rank ≤ (pencil c z).rank ∧
      ∀ i ∈ s, ∃ q : ℚ, (q : K) = z i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x,le_rfl,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨z,hz,hs⟩ := ih
    obtain ⟨q,hq⟩ := replace_one c z k
    refine ⟨_,hz.trans hq,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨q,by simp⟩
    · rw [Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ hi))]
      exact hs i hi

/-- Rank attained over K can be matched or exceeded over ℚ. -/
theorem rational_rank (K : Type) [Field K] [CharZero K] (c : I → I → I → ℚ) (x : I → K) :
    ∃ y : I → ℚ, (Matrix.of fun i j => ∑ t, (c i j t : K) * x t).rank ≤
      (Matrix.of fun i j => ∑ t, c i j t * y t).rank := by
  obtain ⟨z,hz,h⟩ := replace_many c x Finset.univ
  choose y hy using fun i => h i (Finset.mem_univ i)
  let A := Matrix.of fun i j => ∑ t, c i j t * y t
  have he : A.map (Rat.castHom K) = pencil c z := by
    ext i j
    simp only [A,pencil,Matrix.map_apply,Matrix.of_apply,map_sum,map_mul]
    change (∑ t, (c i j t : K) * (y t : K)) = _
    simp only [hy]
  have hA := rank_map_le (Rat.castHom K) A
  rw [he] at hA
  exact ⟨y,hz.trans hA⟩

end
end Seaweed.Kirillov
