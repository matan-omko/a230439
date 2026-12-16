import IndexOne.IndexCoordinates
import IndexOne.RationalRank

/-!
# Descent of the Lie index along rational structure constants

A nonzero determinant remains nonzero after extending scalars. For the
opposite inequality one specializes the coordinates of a functional to
rational values while preserving a nonzero minor. Thus the two minima
of stabilizer dimensions coincide.
-/
namespace Seaweed.Kirillov
open Module Matrix
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

/-- A field map preserves every witness to a rank lower bound. -/
theorem rank_le_map {k K : Type} [Field k] [Field K] (ι : k →+* K) (A : Matrix I J k) :
    A.rank ≤ (A.map ι).rank := by
  obtain ⟨M,N,hm⟩ := CascadeLimit.compress A
  have hd : ι (M * A * N).det ≠ 0 := fun he =>
    hm (ι.injective (he.trans (map_zero ι).symm))
  rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,Matrix.map_mul] at hd
  have hr := Matrix.rank_of_isUnit _
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  rw [Fintype.card_fin] at hr
  exact hr.symm.le.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

/-- Matrix rank is unchanged by extension of the ground field. -/
theorem rank_map_eq {k K : Type} [Field k] [Field K] (ι : k →+* K) (A : Matrix I J k) :
    (A.map ι).rank = A.rank :=
  le_antisymm (rank_map_le ι A) (rank_le_map ι A)

variable {L Q : Type} (K : Type) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieRing Q] [LieAlgebra ℚ Q] [FiniteDimensional ℚ Q]
    (b : Basis I K L) (a : Basis I ℚ Q)
    (he : ∀ i j t, b.repr ⁅b i,b j⁆ t = (a.repr ⁅a i,a j⁆ t : K))

include he

theorem index_le_rational : index K L ≤ index ℚ Q := by
  obtain ⟨g,hg⟩ := index_attained ℚ Q
  let f : Dual K L := b.constr K (fun t => (g (a t) : K))
  have hm : (Matrix.of fun i j => g ⁅a i,a j⁆).map (Rat.castHom K) =
      Matrix.of fun i j => f ⁅b i,b j⁆ := by
    ext i j
    change (g ⁅a i,a j⁆ : K) = f ⁅b i,b j⁆
    rw [expand_bracket ℚ a,expand_bracket K b,Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Rat.cast_mul,he]
    simp only [f,Basis.constr_basis]
  have hr := rank_le_map (Rat.castHom K) (Matrix.of fun i j => g ⁅a i,a j⁆)
  rw [hm] at hr
  have hg' := index_rank ℚ a g
  have hf := index_rank K b f
  have hle := index_le f
  omega

theorem rational_le_index : index ℚ Q ≤ index K L := by
  obtain ⟨f,hf⟩ := index_attained K L
  obtain ⟨y,hy⟩ := rational_rank K (fun i j t => a.repr ⁅a i,a j⁆ t) (fun t => f (b t))
  let g : Dual ℚ Q := a.constr ℚ y
  have hy' : (Matrix.of fun i j => f ⁅b i,b j⁆).rank ≤
      (Matrix.of fun i j => g ⁅a i,a j⁆).rank := by
    simp only [expand_bracket K b,expand_bracket ℚ a,he,g,Basis.constr_basis]
    exact hy
  have hf' := index_rank K b f
  have hg := index_rank ℚ a g
  have hle := index_le g
  omega

/-- Common rational structure constants imply equality of Lie indices. -/
theorem rational_index : index K L = index ℚ Q :=
  le_antisymm (index_le_rational K b a he) (rational_le_index K b a he)

end
end Seaweed.Kirillov
