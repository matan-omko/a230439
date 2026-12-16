import IndexOne.LineMid
import IndexOne.LineGroup

/-!
# Literal cascade labels and signed middle edges in type A

A mirrored pair determines a unique coordinate difference on each row.
The second row contributes the negative difference because its matrix
unit reverses the pair of endpoints.
-/
noncomputable section
namespace Seaweed.Standard.Line
open Family Seaweed.Classical

variable (K : Type) [Field K] {r : ℕ}

def midRoot (a : Row r) (x : Mid a) : ↥(rootsA K r a) :=
  ⟨root K x.val.val.1 x.val.val.2, x.val.val.1, x.val.val.2,
    (mid_iff a _ _).mpr ⟨x.val.property.1,x.val.property.2,x.property⟩,rfl⟩

variable [CharZero K]

theorem midRoot_bijective (a : Row r) : Function.Bijective (midRoot K a) := by
  constructor
  · intro x y he
    have h := root_injective K x.val.property.1.ne y.val.property.1.ne
      (congrArg Subtype.val he)
    exact Subtype.ext (Subtype.ext (Prod.ext h.1 h.2))
  · rintro ⟨f,i,j,hm,rfl⟩
    obtain ⟨hlt,hl,hr⟩ := (mid_iff a i j).mp hm
    exact ⟨⟨⟨(i,j),hlt,hl⟩,hr⟩,rfl⟩

def labelRow (a : Row r) : ↥(rootsA K r a) ≃ Mid a :=
  (Equiv.ofBijective _ (midRoot_bijective K a)).symm

theorem labelRow_root (a : Row r) (i : ↥(rootsA K r a)) :
    root K (labelRow K a i).val.val.1 (labelRow K a i).val.val.2 = i.val :=
  congrArg Subtype.val ((labelRow K a).symm_apply_apply i)

def labels (p : Pair r) : CascadeLimit.Labels K .A r p ≃ Mids p :=
  Equiv.sumCongr (labelRow K p.1) (labelRow K p.2)

theorem labels_left (p : Pair r) (i : ↥(rootsA K r p.1)) :
    let z := ends p (midEdge p (labels K p (.inl i)))
    root K z.1 z.2 = i.val :=
  labelRow_root K p.1 i

theorem labels_right (p : Pair r) (i : ↥(rootsA K r p.2)) :
    let z := ends p (midEdge p (labels K p (.inr i)))
    root K z.1 z.2 = -i.val :=
  (root_flip K (labelRow K p.2 i).val.val.1 (labelRow K p.2 i).val.val.2).trans
    (congrArg Neg.neg (labelRow_root K p.2 i))

end Seaweed.Standard.Line
