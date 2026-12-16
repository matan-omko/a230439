import IndexOne.CascadeLimitChain

/-!
# Changing the labels of a signed cascade

The coordinates, signs and pairing of the remaining roots stay fixed.
-/
namespace Seaweed.CascadeLimit.Chain
noncomputable section
variable {K S T O : Type} [Field K] {r : ℕ} (D : Chain K r S O) (e : T ≃ S)

private theorem layer_reindex (x : T ⊕ O) :
    e (layer (e.symm ∘ D.owner) x) = layer D.owner (Sum.map e id x) := by
  cases x with
  | inl => rfl
  | inr u => exact e.apply_symm_apply (D.owner u)

def reindex : Chain K r T O where
  root := D.root ∘ Sum.map e id
  distinct := D.distinct.comp (e.injective.sumMap Function.injective_id)
  ht := D.ht ∘ Sum.map e id
  regular x := D.regular _
  heightVec := D.heightVec
  height x := D.height _
  owner := e.symm ∘ D.owner
  level := D.level ∘ e
  coroot := D.coroot ∘ e
  sameSide x := by
    simp only [Function.comp_apply,Sum.map_inl,layer_reindex]
    exact D.sameSide _
  own x := by
    have hu : units x = units (Sum.map e id x) := by cases x <;> rfl
    simp only [Function.comp_apply,layer_reindex]
    rw [hu]
    exact D.own _
  later c x hs hl hn := by
    simp only [Function.comp_apply,Sum.map_inl,layer_reindex] at hs hl ⊢
    exact D.later _ _ hs hl (by rw [← layer_reindex]; exact e.injective.ne hn)
  partner := D.partner
  partnerSide u := D.partnerSide u
  pair u := by
    simp only [Function.comp_apply,Sum.map_inl,Sum.map_inr,id_eq,Equiv.apply_symm_apply]
    exact D.pair u

@[simp] theorem reindex_root (x : T ⊕ O) :
    (D.reindex e).root x = D.root (Sum.map e id x) := rfl

@[simp] theorem reindex_partner : (D.reindex e).partner = D.partner := rfl

end
end Seaweed.CascadeLimit.Chain
