import IndexOne.CascadeLimitUpper
import IndexOne.ClassicalIndex

/-!
# Structural upper-bound input for all classical families

The labels of the signed cascade are the actual coordinate roots on
the two sides. Their independence is supplied by the cascade basis
theorems. The input remaining here concerns root layers and brackets.
-/
namespace Seaweed.CascadeLimit
open Seaweed.Classical
noncomputable section

def literal (K : Type) [Field K] (X : Family) (r : ℕ) :
    Composition (r+1) → Set (RootSpace K r) :=
  match X with
  | .A => rootsA K r
  | .B => rootsB K r
  | .C => rootsC K r
  | .D => rootsD K r

variable {K : Type} [Field K] {X : Family} {r : ℕ} {p : Family.Pair r}

theorem literal_span (K : Type) [Field K] (X : Family) (r : ℕ) (a : Composition (r+1)) :
    Submodule.span K (literal K X r a) = X.spans K r a := by
  cases X <;> rfl

theorem literal_basis (K : Type) [Field K] [NeZero (2 : K)] (X : Family) (r : ℕ)
    (a : Composition (r+1)) : ∃ m, CascadeBasis K (literal K X r a) m := by
  cases X with
  | A => exact ⟨_,basisA K r a⟩
  | B => exact ⟨_,basisB K r a⟩
  | C => exact ⟨_,basisC K r a⟩
  | D => exact ⟨_,basisD K r a⟩

abbrev Labels (K : Type) [Field K] (X : Family) (r : ℕ) (p : Family.Pair r) :=
  ↥(literal K X r p.1) ⊕ ↥(literal K X r p.2)

/-- Data for one actual Lie algebra, at one rank and one ordered input. -/
structure UpperData (L : Type) [LieRing L] (K : Type) [Field K] [LieAlgebra K L]
    (X : Family) (r : ℕ) (p : Family.Pair r) where
  O : Type
  [finiteO : Finite O]
  chain : Chain K r (Labels K X r p) O
  e : Basis (Fin r ⊕ Labels K X r p ⊕ O) K L
  labels : chain.realizes
  cartan : chain.inCartan e
  nonzero : chain.pairsNonzero e

attribute [instance] UpperData.finiteO
variable {L : Type} [LieRing L] [LieAlgebra K L] [CharZero K]

theorem UpperData.upper [FiniteDimensional K L] (U : UpperData L K X r p) :
    Kirillov.index K L ≤ X.index K r p := by
  obtain ⟨_,hs⟩ := literal_basis K X r p.1
  obtain ⟨_,ht⟩ := literal_basis K X r p.2
  have h := U.chain.upper U.e hs ht U.labels U.cartan U.nonzero
  rw [literal_span,literal_span,Family.spans_eq,Family.spans_eq,rankIndex_eq] at h
  rwa [Family.index_eq]

end
end Seaweed.CascadeLimit
