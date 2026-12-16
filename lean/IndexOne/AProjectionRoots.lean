import IndexOne.AQuotient
import IndexOne.IncidenceRoots

/-!
# Literal type A differences on the rank-r quotient

Use representatives with last coordinate zero. In these coordinates each
root joining a mirrored pair i,j is still eᵢ - eⱼ, with the final coordinate
functional understood to vanish. The projected incidence row spans precisely
these forms.
-/
namespace Seaweed.Classical
open Cascade CascadeA Module
noncomputable section
variable (K : Type) [Field K]

def rootsA (r : ℕ) (a : Composition (r+1)) : Set (RootSpace K r) :=
  {f | ∃ i j : Fin (r+1), Atom.same i j ∈ row a ∧
     f = coord K r i.val - coord K r j.val}

def spanA (r : ℕ) (a : Composition (r+1)) : RootSpan K r :=
  Submodule.span K (rootsA K r a)

private def sectionA {r : ℕ} (x : Fin r → K) (i : Fin (r+1)) :=
  coord K r i.val x

private theorem section_diffs {r : ℕ} (x : Fin r → K) : diffs (sectionA K x) = x := by
  funext i
  simp [diffs,sectionA,coord,i.isLt,Atom.form]

private theorem root_valid {r : ℕ} (a : Composition (r+1)) (x : Fin r → K) :
    Valid (row a) (sectionA K x) ↔ x ∈ (spanA K r a).dualCoannihilator := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h f hf
    unfold spanA at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i,j,he,rfl⟩ := hf
      exact sub_eq_zero.mpr (h _ he)
    | zero => rfl
    | add f g _ _ hf hg => simp [hf,hg]
    | smul c f _ hf => simp [hf]
  · intro h e he
    obtain ⟨i,j,rfl⟩ := pure_row a e he
    have hf : coord K r i.val - coord K r j.val ∈ spanA K r a :=
      Submodule.subset_span ⟨i,j,he,rfl⟩
    exact sub_eq_zero.mp (h _ hf)

theorem spanA_eq (r : ℕ) (a : Composition (r+1)) :
    spanA K r a = Cascade.span K (projected r a) := by
  have e : (spanA K r a).dualCoannihilator =
      (Cascade.span K (projected r a)).dualCoannihilator := by
    ext x
    rw [← root_valid, ← valid_iff K,← valid_diffs (pure_row a), section_diffs]
    rfl
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := spanA K r a),
    e, Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem indexA (r : ℕ) (a b : Composition (r+1)) :
    rankIndex K (spanA K r a) (spanA K r b) = idx K (projected r) a b := by
  rw [spanA_eq,spanA_eq,rankIndex_eq]

end
end Seaweed.Classical
