import Mathlib.Data.Matrix.Rank

/-!
# Rank of the leading form for a weighted cascade

The labels H, C and O stand for Cartan vectors, signed cascade roots,
and all other roots. On O a nonzero weighted permutation suffices. Thus
the proof works whether or not the weights are normalized.
-/
namespace Seaweed.CascadeLimit
open Module Matrix
noncomputable section

variable {K H C O : Type} [Field K] [DecidableEq O]

def blocks (B : Matrix H C K) (σ : Equiv.Perm O) (w : O → K) :
    Matrix (H ⊕ C ⊕ O) (H ⊕ C ⊕ O) K :=
  Matrix.of fun i j => match i, j with
    | .inl h, .inr (.inl c) => B h c
    | .inr (.inl c), .inl h => -B h c
    | .inr (.inr u), .inr (.inr v) => if v = σ u then w u else 0
    | _, _ => 0

variable [Fintype H] [Fintype C] [Fintype O]
variable (B : Matrix H C K) (σ : Equiv.Perm O) (w : O → K)

private theorem radical {x : H ⊕ C ⊕ O → K}
    (hx : x ∈ LinearMap.ker (blocks B σ w).mulVecLin) :
    (fun h => x (.inl h)) ∈ LinearMap.ker Bᵀ.mulVecLin ∧
    (fun c => x (.inr (.inl c))) ∈ LinearMap.ker B.mulVecLin ∧
    ∀ u, w u * x (.inr (.inr (σ u))) = 0 := by
  rw [LinearMap.mem_ker] at hx
  have he := fun i => congrFun hx i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Pi.zero_apply] at he
  refine ⟨?_,?_,?_⟩
  · rw [LinearMap.mem_ker]
    funext c
    simpa [blocks,Matrix.mulVec,dotProduct,Matrix.vecMul,mul_comm,Finset.sum_neg_distrib] using he (.inr (.inl c))
  · rw [LinearMap.mem_ker]
    funext h
    simpa [blocks,Matrix.mulVec,dotProduct] using he (.inl h)
  · intro u
    simpa [blocks,ite_mul] using he (.inr (.inr u))

/-- Restriction of a radical vector to H and C determines it uniquely. -/
theorem blocks_rank (hw : ∀ u, w u ≠ 0) :
    2 * B.rank + Fintype.card O ≤ (blocks B σ w).rank := by
  let R := LinearMap.ker (blocks B σ w).mulVecLin
  let F : R →ₗ[K] LinearMap.ker Bᵀ.mulVecLin × LinearMap.ker B.mulVecLin :=
    { toFun := fun x =>
        (⟨_, (radical B σ w x.property).1⟩, ⟨_, (radical B σ w x.property).2.1⟩)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hz : ∀ x : R, ∀ u : O, x.val (.inr (.inr u)) = 0 := by
    intro x u
    obtain ⟨v,rfl⟩ := σ.surjective u
    exact (mul_eq_zero.mp ((radical B σ w x.property).2.2 v)).resolve_left (hw v)
  have hf : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    funext i
    rcases i with h' | c | u
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) h'
    · exact congrFun (congrArg Subtype.val (congrArg Prod.snd h)) c
    · rw [hz,hz]
  have hl := LinearMap.finrank_le_finrank_of_injective hf
  rw [finrank_prod] at hl
  have ht (M N : Type) [Fintype N] (A : Matrix M N K) :
      A.rank + finrank K (LinearMap.ker A.mulVecLin) = Fintype.card N := by
    rw [← finrank_pi K]
    exact LinearMap.finrank_range_add_finrank_ker _
  have ht₁ := ht _ _ Bᵀ
  rw [Matrix.rank_transpose] at ht₁
  have ht₂ := ht _ _ B
  have ht₃ := ht _ _ (blocks B σ w)
  rw [Fintype.card_sum,Fintype.card_sum] at ht₃
  unfold R at hl
  omega

end
end Seaweed.CascadeLimit
