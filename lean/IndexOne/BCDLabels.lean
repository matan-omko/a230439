import IndexOne.BCDRoot
import IndexOne.BCDLiteral
import IndexOne.BCDPath

/-!
# Identifying the two sets of matrix labels with literal cascade roots

The positive side keeps the sign of the coordinate root. The negative
side uses the transpose matrix and reverses that sign.
-/
noncomputable section
namespace Seaweed.Standard.Fold
open Family CascadeLimit
variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ} (hr : X.startsAt ≤ r)

def midRoot (a : Row r) (x : Mid X a) : ↥(literal K X r a) :=
  ⟨root K X x.val.val,by
    rw [literal_eq K X hx hr]
    exact ⟨x.val.val,x.property,rfl⟩⟩

variable [CharZero K]

theorem midRoot_bijective (a : Row r) : Function.Bijective (midRoot K X hx hr a) := by
  constructor
  · intro x y he
    exact Subtype.ext (Subtype.ext (root_injective K X x.val.property.1 y.val.property.1
      (congrArg Subtype.val he)))
  · rintro ⟨f,hf⟩
    rw [literal_eq K X hx hr] at hf
    obtain ⟨t,ht,rfl⟩ := hf
    have h := (inRow_iff X hx hr a t).mp (center_mem X hx hr a t ht)
    exact ⟨⟨⟨t,h⟩,ht⟩,rfl⟩

def labelRow (a : Row r) : ↥(literal K X r a) ≃ Mid X a :=
  (Equiv.ofBijective _ (midRoot_bijective K X hx hr a)).symm

theorem labelRow_root (a : Row r) (i : ↥(literal K X r a)) :
    root K X (labelRow K X hx hr a i).val.val = i.val :=
  congrArg Subtype.val ((labelRow K X hx hr a).symm_apply_apply i)

def labels (p : Pair r) : Labels K X r p ≃ Mids X p :=
  Equiv.sumCongr (labelRow K X hx hr p.1) (labelRow K X hx hr p.2)

theorem labels_left (p : Pair r) (i : ↥(literal K X r p.1)) :
    signedRoot K X p (midEdge X p (labels K X hx hr p (.inl i))) = i.val :=
  labelRow_root K X hx hr p.1 i

theorem labels_right (p : Pair r) (i : ↥(literal K X r p.2)) :
    signedRoot K X p (midEdge X p (labels K X hx hr p (.inr i))) = -i.val :=
  congrArg Neg.neg (labelRow_root K X hx hr p.2 i)

end Seaweed.Standard.Fold
