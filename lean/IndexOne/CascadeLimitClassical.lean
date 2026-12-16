import IndexOne.CascadeLimit
import IndexOne.CascadeBases

/-!
# The upper bound for the cascade spans

A presentation records a Cartan basis, the two signed cascades and the
remaining root vectors, together with degree and bracket data. No rank
or stabilizer estimate is part of a presentation.
-/
namespace Seaweed.CascadeLimit
open Module Matrix Seaweed.Classical
noncomputable section

variable {K : Type} [Field K] {r : ℕ} {S : Type}

def columns (γ : S → RootSpace K r) : Matrix (Fin r) S K :=
  Matrix.of fun i c => γ c (Pi.basisFun K (Fin r) i)

theorem columns_rank [Fintype S] (γ : S → RootSpace K r) :
    (columns γ).rank = finrank K (Submodule.span K (Set.range γ)) := by
  let e := (Pi.basisFun K (Fin r)).toDualEquiv
  have he : e ∘ (columns γ).col = γ := by
    funext c
    apply (Pi.basisFun K (Fin r)).ext
    intro i
    simp only [Function.comp_apply,e,Basis.toDualEquiv_apply,Basis.toDual_apply_left,
      Pi.basisFun_repr,Matrix.col_apply,columns,Matrix.of_apply]
  rw [Matrix.rank_eq_finrank_span_cols]
  have h := (e.submoduleMap (Submodule.span K (Set.range (columns γ).col))).finrank_eq
  rw [Submodule.map_span,LinearEquiv.coe_coe,← Set.range_comp,he] at h
  exact h

/-- Finite structure-constant data for a weighted degeneration. -/
structure Presentation (L : Type) [LieRing L] [LieAlgebra K L] (U W : RootSpan K r) where
  S : Type
  O : Type
  [finiteS : Fintype S]
  [finiteO : Fintype O]
  [decO : DecidableEq O]
  e : Basis (Fin r ⊕ S ⊕ O) K L
  degree : Fin r ⊕ S ⊕ O → ℕ
  γ : S → RootSpace K r
  σ : Equiv.Perm O
  w : O → K
  nonzero : ∀ u, w u ≠ 0
  size : Fintype.card S = finrank K U + finrank K W
  span : Submodule.span K (Set.range γ) = U ⊔ W
  filtered : Filtered e degree pick
  leading : initial e degree pick = blocks (columns γ) σ w

attribute [instance] Presentation.finiteS Presentation.finiteO Presentation.decO

variable {L : Type} [LieRing L] [LieAlgebra K L] {U W : RootSpan K r}

theorem Presentation.upper [Infinite K] [FiniteDimensional K L] (P : Presentation L U W) :
    Kirillov.index K L ≤ rankIndex K U W := by
  have h := index_upper P.e P.degree (columns P.γ) P.σ P.w P.nonzero P.filtered P.leading
  rw [Fintype.card_fin,P.size,columns_rank,P.span] at h
  simp only [rankIndex]
  omega

end
end Seaweed.CascadeLimit
