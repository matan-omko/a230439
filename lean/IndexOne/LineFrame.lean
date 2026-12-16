import IndexOne.LineEntry

/-!
# The type A Cartan pairing and its cascade frame

Extend the first r coordinates by the negative of their sum. The ordinary
bilinear dot product on these r+1 entries is nondegenerate since a constant
trace-zero vector vanishes in characteristic zero. On any difference root
it reads the difference of the corresponding entries.
-/

noncomputable section
namespace Seaweed.Standard.Line
open Module Seaweed.Classical

variable (K : Type) [RCLike K] {r : ℕ}

private def cartForm (r : ℕ) : LinearMap.BilinForm K (H K r) :=
  LinearMap.mk₂ K
    (fun x y : H K r => ∑ i : V r, getEntry K i x * getEntry K i y)
    (fun _ _ _ => by simp only [map_add, add_mul,Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [map_smul,smul_eq_mul,mul_assoc,Finset.mul_sum])
    (fun _ _ _ => by simp only [map_add, mul_add,Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [map_smul,smul_eq_mul,Finset.mul_sum,mul_left_comm])

private theorem cartForm_apply (x y : H K r) :
    cartForm K r x y = ∑ i : V r, entry K x i * entry K y i := rfl

private theorem cartForm_root (z : H K r) (i j : V r) :
    cartForm K r z (root K i j) = entry K z i - entry K z j := by
  simp [cartForm_apply,entry_root,mul_sub,mul_ite,Finset.sum_sub_distrib]

theorem entry_ext {x y : H K r} (he : ∀ i : V r, entry K x i = entry K y i) : x = y := by
  apply (Pi.basisFun K (Fin r)).ext
  intro i
  simpa [entry] using he i.castSucc

private theorem cartForm_nondegenerate (r : ℕ) : (cartForm K r).Nondegenerate := by
  intro z hz
  have he (i j : V r) : entry K z i = entry K z j :=
    sub_eq_zero.mp ((cartForm_root K z i j).symm.trans (hz _))
  apply entry_ext K
  intro i
  have h := sum_entry K z
  have he' : (∑ j : V r, entry K z j) = ∑ _j : V r, entry K z i :=
    Finset.sum_congr rfl fun j _ => he j i
  rw [he', Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hn : ((r+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [(mul_eq_zero.mp h).resolve_left hn]
  exact (map_zero (getEntry K i)).symm

/-- The trace pairing on the diagonal model of the type A Cartan subalgebra. -/
def cartPair (r : ℕ) : H K r ≃ₗ[K] Dual K (H K r) :=
  (cartForm K r).toDual (cartForm_nondegenerate K r)

theorem cartPair_apply (x y : H K r) :
    cartPair K r x y = ∑ i : V r, entry K x i * entry K y i := rfl

theorem cartPair_sym (r : ℕ) : ∀ x y, cartPair K r x y = cartPair K r y x := by
  intro x y
  rw [cartPair_apply,cartPair_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem cartPair_root (i j : V r) (z : H K r) :
    cartPair K r (root K i j) z = entry K z i - entry K z j := by
  rw [cartPair_sym]
  exact cartForm_root K z i j

theorem mid_pair (a : Row r) (i : Mid a) : cartPair K r (midH K a i) = midα K a i :=
  LinearMap.ext (cartPair_root K _ _)

private theorem mid_orth (a : Row r) (i j : Mid a) (hne : i ≠ j) :
    cartPair K r (midH K a i) (midH K a j) = 0 := by
  have hs : Function.Involutive (rev a) := MaskBridge.row_involutive (n := r+1) a
  have hl : i.val.val.1 ≠ j.val.val.1 := by
    intro he
    apply hne
    exact Subtype.ext (Subtype.ext (Prod.ext he (i.property.symm.trans
      ((congrArg (rev a) he).trans j.property))))
  have hr : i.val.val.2 ≠ j.val.val.2 := by
    rw [← i.property,← j.property]
    exact hs.injective.ne hl
  have cross (u v : Mid a) : u.val.val.1 ≠ v.val.val.2 := by
    intro he
    have he' : u.val.val.2 = v.val.val.1 := by
      rw [← u.property,he,← v.property,hs _]
    exact (u.val.property.1.trans ((he' ▸ v.val.property.1 : u.val.val.2 < v.val.val.2))).ne he
  rw [midH,midH,cartPair_root,entry_root,entry_root,if_neg hl,
    if_neg (cross i j),if_neg (cross j i).symm,if_neg hr]
  simp

theorem frame (a : Row r) :
    Weyl.Frame (cartPair K r) (spanA K r a) (midH K a) (midα K a) := by
  constructor
  · have he : Set.range (midH K a) = rootsA K r a := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact (midRoot K a i).property
      · intro hz
        exact ⟨labelRow K a ⟨z,hz⟩,labelRow_root K a ⟨z,hz⟩⟩
    rw [he,spanA]
  · exact mid_orth K a
  · intro i
    exact ⟨1,by rw [one_smul,mid_pair]⟩
  · intro i
    rw [← mid_pair,midH,cartPair_root,entry_root,entry_root]
    simp [i.val.property.1.ne, i.val.property.1.ne']
    norm_num

end Seaweed.Standard.Line
end
