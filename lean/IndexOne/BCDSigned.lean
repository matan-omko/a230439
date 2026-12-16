import IndexOne.BCDLayout

/-! # Reordering signed matrix roots into cascade and off-cascade parts -/
noncomputable section
namespace Seaweed.Standard.Fold
open Family
variable {r : ℕ}

def signedRoot (K : Type) [Field K] (X : Family) (p : Pair r) : Signed X p → H K r :=
  Sum.elim (fun x => root K X x.val) (fun x => -root K X x.val)

variable (X : Family) (p : Pair r)

abbrev Mids := Mid X p.1 ⊕ Mid X p.2
abbrev Offs := Off X p.1 ⊕ Off X p.2
def midEdge : Mids X p → Signed X p := Sum.map Subtype.val Subtype.val
def offEdge : Offs X p → Signed X p := Sum.map Subtype.val Subtype.val
def ungroup : Mids X p ⊕ Offs X p → Signed X p := Sum.elim (midEdge X p) (offEdge X p)

theorem ungroup_bijective : Function.Bijective (ungroup X p) := by
  constructor
  · intro u v
    rcases u with (a|a)|(a|a) <;> rcases v with (b|b)|(b|b) <;>
      simp only [ungroup,Sum.elim_inl,Sum.elim_inr,midEdge,offEdge,Sum.map_inl,
        Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] <;>
      try simp only [Subtype.val_inj,imp_self,IsEmpty.forall_iff,false_implies]
    all_goals
      intro he
      have ha := a.property
      rw [he] at ha
      have hb := b.property
      contradiction
  · rintro (x|x)
    · by_cases h : Center X p.1 x.val
      · exact ⟨.inl (.inl ⟨x,h⟩),rfl⟩
      · exact ⟨.inr (.inl ⟨x,h⟩),rfl⟩
    · by_cases h : Center X p.2 x.val
      · exact ⟨.inl (.inr ⟨x,h⟩),rfl⟩
      · exact ⟨.inr (.inr ⟨x,h⟩),rfl⟩

def grouped : Mids X p ⊕ Offs X p ≃ Signed X p :=
  Equiv.ofBijective _ (ungroup_bijective X p)

end Seaweed.Standard.Fold
