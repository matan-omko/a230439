import IndexOne.LineBasis
import IndexOne.LineSpan
import IndexOne.LineGroup

/-!
# The matrix basis in an arbitrary interval order

Keep the corrected diagonal basis fixed. Reindex the signed matrix units
by any equivalence, including the order by reversal layers.
-/
noncomputable section
namespace Seaweed.Standard.Line
open Family

variable (K : Type) [Field K] [CharZero K] {r : ℕ} (p : Pair r) {I : Type}

def ordered (e : I ≃ Signed p) : Basis (Fin r ⊕ I) K (algebra K .A r p) :=
  ((Basis.span (independent K p)).map
    (LinearEquiv.ofEq _ _ (span_eq K p))).reindex ((Equiv.refl (Fin r)).sumCongr e.symm)

@[simp] theorem ordered_diag (e : I ≃ Signed p) (i : Fin r) :
    (ordered K p e (.inl i)).val = diag K r i := by
  erw [ordered, Basis.reindex_apply, Basis.map_apply]
  exact Basis.span_apply (independent K p) (.inl i)

@[simp] theorem ordered_vec (e : I ≃ Signed p) (i : I) :
    (ordered K p e (.inr i)).val = vec K p (e i) := by
  erw [ordered, Basis.reindex_apply, Basis.map_apply]
  exact Basis.span_apply (independent K p) (.inr (e i))

end Seaweed.Standard.Line
