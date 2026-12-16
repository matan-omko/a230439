import IndexOne.LineRev

/-!
# Opposite halves of a cascade interval

An interval inside one block belongs to the cascade precisely when its
endpoints are mirror images. Every other interval can be completed to a
cascade interval by adjoining exactly one partner on its left or right.
The partner operation is a fixed-point-free involution.
-/
noncomputable section
namespace Seaweed.Standard.Line

variable {r : ℕ} (a : Row r)

private theorem twice (i : V r) : rev a (rev a i) = i :=
  MaskBridge.row_involutive (n := r+1) a i

private def outer (x : V r × V r) : V r × V r :=
  if x.2 < rev a x.1 then (x.1,rev a x.1) else (rev a x.2,x.2)

private def mate (x : V r × V r) : V r × V r :=
  if x.2 < rev a x.1 then (x.2,rev a x.1) else (rev a x.2,x.1)

private theorem same_sum {i j : V r} (h : i < j) (hl : Link a i j) :
    i.val + (rev a i).val = j.val + (rev a j).val :=
  rev_sum a i j hl (fun _ hk hk' => (Nat.not_le_of_lt h (le_trans hk hk'.le)).elim)

private theorem flipped {i j : V r} (h : i < j) (hl : Link a i j)
    (hn : rev a i ≠ j) (e : ¬ j < rev a i) : rev a j < i := by
  have h₁ : (rev a i).val < j.val := lt_of_le_of_ne (le_of_not_gt e) (fun h => hn (Fin.ext h))
  have h₂ := same_sum a h hl
  change (rev a j).val < i.val
  omega

private theorem reversed {i j : V r} (h : i < j) (hl : Link a i j) : rev a j < rev a i := by
  have h₂ := same_sum a h hl
  change (rev a j).val < (rev a i).val
  change i.val < j.val at h
  omega


/-- The unique cascade interval completed by this off-cascade interval. -/
def owner (u : Off a) : Mid a := by
  refine ⟨⟨outer a u.val.val,?_⟩,?_⟩
  · obtain ⟨⟨⟨i,j⟩,h,hl⟩,hn⟩ := u
    change rev a i ≠ j at hn
    change i < j at h
    unfold outer
    dsimp only
    split
    · rename_i e
      exact ⟨h.trans e,(rev_link a i).1⟩
    · rename_i e
      exact ⟨(flipped a h hl hn e).trans h,(rev_link a j).2⟩
  · change rev a (outer a u.val.val).1 = (outer a u.val.val).2
    unfold outer
    split
    · rfl
    · exact twice a _

private def partnerMap (u : Off a) : Off a := by
  refine ⟨⟨mate a u.val.val,?_⟩,?_⟩
  · obtain ⟨⟨⟨i,j⟩,h,hl⟩,hn⟩ := u
    change rev a i ≠ j at hn
    change i < j at h
    unfold mate
    dsimp only
    split
    · rename_i e
      exact ⟨e,fun k hk hk' => (rev_link a i).1 k (Nat.le_trans h.le hk) hk'⟩
    · rename_i e
      exact ⟨flipped a h hl hn e,fun k hk hk' => (rev_link a j).2 k hk (Nat.lt_trans hk' h)⟩
  · obtain ⟨⟨⟨i,j⟩,h,hl⟩,hn⟩ := u
    change i < j at h
    change rev a (mate a (i,j)).1 ≠ (mate a (i,j)).2
    unfold mate
    split
    · exact (reversed a h hl).ne
    · change rev a (rev a j) ≠ i
      rw [twice]
      exact h.ne'

private theorem mate_pair (u : Off a) :
    mate a (mate a u.val.val) = u.val.val ∧
    outer a (mate a u.val.val) = outer a u.val.val := by
  obtain ⟨⟨⟨i,j⟩,h,hl⟩,hn⟩ := u
  change i < j at h
  have hj : ¬ rev a i < rev a j := not_lt_of_ge (reversed a h hl).le
  by_cases e : j < rev a i <;> simp [mate,outer,e,twice,h,hj]

private theorem partnerMap_involutive : Function.Involutive (partnerMap a) :=
  fun u => Subtype.ext (Subtype.ext (mate_pair a u).1)

/-- Swapping the two pieces of the same cascade interval. -/
def partner : Equiv.Perm (Off a) :=
  ⟨partnerMap a,partnerMap a,
    partnerMap_involutive a,partnerMap_involutive a⟩

@[simp] theorem partner_partner (u : Off a) :
    partner a (partner a u) = u :=
  partnerMap_involutive a u

@[simp] theorem owner_partner (u : Off a) :
    owner a (partner a u) = owner a u :=
  Subtype.ext (Subtype.ext (mate_pair a u).2)

theorem pair_ends (u : Off a) :
    let x := u.val.val
    let y := (partner a u).val.val
    let c := (owner a u).val.val
    (x.1 = c.1 ∧ x.2 = y.1 ∧ y.2 = c.2) ∨
      (y.1 = c.1 ∧ y.2 = x.1 ∧ x.2 = c.2) := by
  change (u.val.val.1 = (outer a u.val.val).1 ∧
    u.val.val.2 = (mate a u.val.val).1 ∧ (mate a u.val.val).2 = (outer a u.val.val).2) ∨
    ((mate a u.val.val).1 = (outer a u.val.val).1 ∧
    (mate a u.val.val).2 = u.val.val.1 ∧ u.val.val.2 = (outer a u.val.val).2)
  unfold outer mate
  split <;> simp

theorem off_ne_partner (u : Off a) : u ≠ partner a u := by
  intro he
  have hp := pair_ends a u
  rw [← he] at hp
  rcases hp with ⟨_,h,_⟩|⟨_,h,_⟩ <;> exact u.val.property.1.ne h.symm

end Seaweed.Standard.Line
end
