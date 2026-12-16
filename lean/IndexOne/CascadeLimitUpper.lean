import IndexOne.CascadeLimitBrackets

/-!
# A Lie index bound from a signed chain of root layers

For independent root sets s and t, a chain with the labels s and -t
and a compatible Cartan eigenbasis suffices. The only nonvanishing
conditions are on actual partner brackets. The cardinality, span,
filtration and form of the highest-degree part are all derived.
-/
namespace Seaweed.CascadeLimit
open Module Seaweed.Classical
noncomputable section
variable {K L O : Type} [Field K] [LieRing L] [LieAlgebra K L] {r : ℕ}
variable {s t : Set (RootSpace K r)} {m n : ℕ}

private theorem size_eq [Fintype s] (hs : CascadeBasis K s m) :
    Fintype.card s = finrank K (Submodule.span K s) := by
  have he := linearIndependent_iff_card_eq_finrank_span.mp hs.2.2
  rw [Subtype.range_coe] at he
  exact he

namespace Chain
variable (D : Chain K r (↥s ⊕ ↥t) O)

/-- The two cascade labels have opposite signs. -/
def realizes : Prop :=
  (∀ x : s, D.root (.inl (.inl x)) = x.val) ∧
  (∀ y : t, D.root (.inl (.inr y)) = -y.val)

theorem span_eq (h : D.realizes) :
    Submodule.span K (Set.range (D.root ∘ Sum.inl)) =
      Submodule.span K s ⊔ Submodule.span K t := by
  rw [← Submodule.span_union]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x|y,rfl⟩
    · rw [Function.comp_apply,h.1]
      exact Submodule.subset_span (Or.inl x.property)
    · rw [Function.comp_apply,h.2]
      exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr y.property))
  · apply Submodule.span_le.mpr
    rintro z (hz|hz)
    · exact Submodule.subset_span ⟨.inl ⟨z,hz⟩,h.1 ⟨z,hz⟩⟩
    · apply (Submodule.neg_mem_iff _).mp
      exact Submodule.subset_span ⟨.inr ⟨z,hz⟩,h.2 ⟨z,hz⟩⟩

variable [CharZero K] [Finite O]
variable (e : Basis (Fin r ⊕ (↥s ⊕ ↥t) ⊕ O) K L)

/-- Construct all structural data for the weighted polynomial argument. -/
def presentation (hs : CascadeBasis K s m) (ht : CascadeBasis K t n)
    (h : D.realizes) (hc : D.inCartan e) (hn : D.pairsNonzero e) :
    Presentation L (Submodule.span K s) (Submodule.span K t) := by
  classical
  letI : Fintype s := hs.1.fintype
  letI : Fintype t := ht.1.fintype
  letI : Fintype O := Fintype.ofFinite O
  exact {
    S := ↥s ⊕ ↥t
    O := O
    e := e
    degree := D.degree
    γ := D.root ∘ Sum.inl
    σ := D.partner
    w := D.pairCoeff e
    nonzero := D.pairCoeff_ne e hc hn
    size := by rw [Fintype.card_sum,size_eq hs,size_eq ht]
    span := D.span_eq h
    filtered := D.filtered e hc
    leading := D.leading e hc }

/-- Upper half of the cascade index formula over any field of characteristic zero. -/
theorem upper [FiniteDimensional K L] (hs : CascadeBasis K s m) (ht : CascadeBasis K t n)
    (h : D.realizes) (hc : D.inCartan e) (hn : D.pairsNonzero e) :
    Kirillov.index K L ≤ rankIndex K (Submodule.span K s) (Submodule.span K t) :=
  (D.presentation e hs ht h hc hn).upper

end Chain
end
end Seaweed.CascadeLimit
