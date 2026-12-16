import IndexOne.LinePartner

/-!
# Coroot values along nested type A layers

The value at the omitted final coordinate is subtracted uniformly. This
leaves all root differences unchanged. In a single block the endpoint
sums of the reversal arcs agree, so distinct successive arcs nest strictly.
-/
namespace Seaweed.Standard.Line
open Seaweed.Classical
noncomputable section
variable (K : Type) [Field K] {r : ℕ}

def vecH (i j : V r) : Fin r → K :=
  fun t => ((if t.val = i.val then 1 else 0) - (if t.val = j.val then 1 else 0)) -
    ((if r = i.val then 1 else 0) - (if r = j.val then 1 else 0))

private theorem coord_vecH (i j t : V r) :
    coord K r t.val (vecH K i j) =
      ((if t.val = i.val then 1 else 0) - (if t.val = j.val then 1 else 0)) -
      ((if r = i.val then 1 else 0) - (if r = j.val then 1 else 0)) := by
  rw [coord]
  split
  · rfl
  · have he : t.val = r := by omega
    rw [he,sub_self,LinearMap.zero_apply]

theorem root_vecH (x y i j : V r) :
    root K x y (vecH K i j) =
      ((if x.val = i.val then 1 else 0) - (if x.val = j.val then 1 else 0)) -
      ((if y.val = i.val then 1 else 0) - (if y.val = j.val then 1 else 0)) := by
  rw [root,LinearMap.sub_apply,coord_vecH,coord_vecH,sub_sub_sub_cancel_right]

theorem layer_two (a : Row r) (c : Mid a) :
    root K c.val.val.1 c.val.val.2 (vecH K c.val.val.1 c.val.val.2) = 2 := by
  have h := Fin.lt_iff_val_lt_val.mp c.val.property.1
  rw [root_vecH]
  simp [h.ne,h.ne',one_add_one_eq_two]

private theorem excludes (a : Row r) (c d : Mid a)
    (hle : c.val.val.1.val ≤ d.val.val.1.val) (hne : c ≠ d) :
    c.val.val.1.val < d.val.val.1.val ∧
      (c.val.val.2.val < d.val.val.1.val ∨ d.val.val.2.val < c.val.val.2.val) := by
  have hlt : c.val.val.1.val < d.val.val.1.val := by
    apply lt_of_le_of_ne hle
    intro he
    have hf : c.val.val.1 = d.val.val.1 := Fin.ext he
    exact hne (Subtype.ext (Subtype.ext (Prod.ext hf
      (c.property.symm.trans ((congrArg (rev a) hf).trans d.property)))))
  refine ⟨hlt,?_⟩
  by_cases h : c.val.val.2.val < d.val.val.1.val
  · exact Or.inl h
  right
  have hs := rev_sum a c.val.val.1 d.val.val.1
    (fun k hk hj => c.val.property.2 k hk (by omega)) (fun k hk hj => by omega)
  rw [c.property,d.property] at hs
  omega

theorem layer_later (a : Row r) (c d : Mid a) (x : Edge a)
    (hle : c.val.val.1.val ≤ d.val.val.1.val) (hne : c ≠ d)
    (hl : d.val.val.1 ≤ x.val.1) (hr : x.val.2 ≤ d.val.val.2) :
    root K x.val.1 x.val.2 (vecH K c.val.val.1 c.val.val.2) = 0 := by
  obtain ⟨h₁,h₂⟩ := excludes a c d hle hne
  have h := Fin.lt_iff_val_lt_val.mp x.property.1
  rw [Fin.le_iff_val_le_val] at hl hr
  rw [root_vecH,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp

theorem owner_contains (a : Row r) (u : Off a) :
    (owner a u).val.val.1 ≤ u.val.val.1 ∧ u.val.val.2 ≤ (owner a u).val.val.2 := by
  have h := (partner a u).val.property.1
  rcases pair_ends a u with ⟨hl,hj,hr⟩|⟨hl,hj,hr⟩
  · rw [hl,hj,← hr]
    exact ⟨le_rfl,h.le⟩
  · rw [← hl,← hj,hr]
    exact ⟨h.le,le_rfl⟩

theorem layer_one (a : Row r) (u : Off a) :
    let c := owner a u
    root K u.val.val.1 u.val.val.2 (vecH K c.val.val.1 c.val.val.2) = 1 := by
  dsimp only
  have hx := Fin.lt_iff_val_lt_val.mp u.val.property.1
  have hy := Fin.lt_iff_val_lt_val.mp (partner a u).val.property.1
  rw [root_vecH]
  rcases pair_ends a u with ⟨hl,hj,hr⟩|⟨hl,hj,hr⟩
  · have hl' := congrArg Fin.val hl
    have hj' := congrArg Fin.val hj
    have hr' := congrArg Fin.val hr
    rw [if_pos hl',if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp
  · have hl' := congrArg Fin.val hl
    have hj' := congrArg Fin.val hj
    have hr' := congrArg Fin.val hr
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos hr']
    simp

theorem root_pair (a : Row r) (u : Off a) :
    root K u.val.val.1 u.val.val.2 +
      root K (partner a u).val.val.1 (partner a u).val.val.2 =
      root K (owner a u).val.val.1 (owner a u).val.val.2 := by
  rcases pair_ends a u with ⟨hl,hj,hr⟩|⟨hl,hj,hr⟩
  · rw [hl,hj,hr,root,root,root,sub_add_sub_cancel]
  · rw [add_comm,hl,hj,hr,root,root,root,sub_add_sub_cancel]

end
end Seaweed.Standard.Line
