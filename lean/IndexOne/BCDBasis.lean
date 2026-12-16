import IndexOne.BCDBasisCore
import IndexOne.BCDSkew

/-! # A basis of each actual orthogonal or symplectic seaweed -/
noncomputable section
namespace Seaweed.Standard.Fold
open Family Module
variable (K : Type) [Field K] [CharZero K] (X : Family) (hx : X ≠ .A)
    {r : ℕ} (hr : X.startsAt ≤ r) (p : Pair r)
include hx hr

theorem span_eq : Submodule.span K (Set.range (basisVec K X p)) =
    (algebra K X r p).toSubmodule := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact basis_mem K X hx hr p i)
  · intro m hm
    exact restrict_span K X hx hr p ⟨m,hm⟩ (ambient_span K X hx hr p _)

def ordered {I : Type} (e : I ≃ Signed X p) :
    Basis (Fin r ⊕ I) K (Sea K X p) :=
  ((Basis.span (independent K X hx hr p)).map
    (LinearEquiv.ofEq _ _ (span_eq K X hx hr p))).reindex ((Equiv.refl (Fin r)).sumCongr e.symm)

@[simp] theorem ordered_diag {I : Type} (e : I ≃ Signed X p) (i : Fin r) :
    (ordered K X hx hr p e (.inl i)).val = diagonal K X r i := by
  erw [ordered, Basis.reindex_apply, Basis.map_apply]
  exact Basis.span_apply (independent K X hx hr p) (.inl i)

@[simp] theorem ordered_vec {I : Type} (e : I ≃ Signed X p) (i : I) :
    (ordered K X hx hr p e (.inr i)).val = signedVec K X p (e i) := by
  erw [ordered, Basis.reindex_apply, Basis.map_apply]
  exact Basis.span_apply (independent K X hx hr p) (.inr (e i))

theorem sea_dim :
    finrank K (Sea K X p) = r + Nat.card (Signed X p) := by
  classical
  rw [finrank_eq_card_basis (ordered K X hx hr p (Equiv.refl _)),
    Fintype.card_sum,Fintype.card_fin,Nat.card_eq_fintype_card]

end Seaweed.Standard.Fold
