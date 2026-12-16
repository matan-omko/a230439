import IndexOne.LineBasis
import IndexOne.LineLabels
import IndexOne.LineLayer

/-!
# Type A signed chains on arbitrary intervals

Use the smaller endpoint of a mirrored pair for the layer order.
Negative intervals reverse their endpoints and the sign of their coroot.
-/
noncomputable section
namespace Seaweed.Standard.Line
open Family CascadeLimit Seaweed.Classical
variable {r : ℕ} (p : Pair r)

def ownerBoth : Offs p → Mids p := Sum.map (owner p.1) (owner p.2)
def mateBoth : Equiv.Perm (Offs p) := Equiv.sumCongr (partner p.1) (partner p.2)
def first : Mids p → ℕ := Sum.elim (fun x => x.val.val.1.val) (fun x => x.val.val.1.val)
def ht (x : Mids p ⊕ Offs p) : ℤ :=
  let z := ends p (ungroup p x)
  z.2.val - (z.1.val : ℤ)

theorem ht_pos (x : Edge p.1) :
    0 < ((ends p (.inl x)).2.val : ℤ) - ((ends p (.inl x)).1.val : ℤ) := by
  change 0 < (x.val.2.val : ℤ) - (x.val.1.val : ℤ)
  have h := Fin.lt_iff_val_lt_val.mp x.property.1
  omega

theorem ht_neg (x : Edge p.2) :
    ((ends p (.inr x)).2.val : ℤ) - ((ends p (.inr x)).1.val : ℤ) < 0 := by
  change (x.val.1.val : ℤ) - (x.val.2.val : ℤ) < 0
  have h := Fin.lt_iff_val_lt_val.mp x.property.1
  omega

theorem sign_mid_l (x : Mid p.1) : 0 < ht p (.inl (.inl x)) := ht_pos p x.val
theorem sign_mid_r (x : Mid p.2) : ¬0 < ht p (.inl (.inr x)) := not_lt_of_gt (ht_neg p x.val)
theorem sign_off_l (x : Off p.1) : 0 < ht p (.inr (.inl x)) := ht_pos p x.val
theorem sign_off_r (x : Off p.2) : ¬0 < ht p (.inr (.inr x)) := not_lt_of_gt (ht_neg p x.val)

variable (K : Type) [Field K] [CharZero K]
def signedRoot (x : Mids p ⊕ Offs p) :=
  root K (ends p (ungroup p x)).1 (ends p (ungroup p x)).2
def cor : Mids p → Fin r → K :=
  Sum.elim (fun x => vecH K x.val.val.1 x.val.val.2) (fun x => -vecH K x.val.val.1 x.val.val.2)

set_option maxHeartbeats 1200000 in
def signedChain : Chain K r (Mids p) (Offs p) where
  root := signedRoot p K
  distinct := by
    intro i j he
    have h := root_injective K (ends_ne p (ungroup p i)) (ends_ne p (ungroup p j)) he
    exact (ungroup_bijective p).1 (ends_injective p (Prod.ext h.1 h.2))
  ht := ht p
  regular := by
    intro x
    have h := mt Fin.ext (ends_ne p (ungroup p x))
    unfold ht
    dsimp only
    omega
  heightVec := heightVec K r
  height := fun _ => eval_height K _ _
  owner := ownerBoth p
  level := first p
  coroot := cor p K
  sameSide := by
    rintro (x | x | x)
    · exact Iff.rfl
    · exact iff_of_true (sign_mid_l p _) (sign_off_l p _)
    · exact iff_of_false (sign_mid_r p _) (sign_off_r p _)
  own := by
    rintro ((x|x)|(x|x))
    · exact layer_two K p.1 x
    · change root K x.val.val.2 x.val.val.1 (-vecH K x.val.val.1 x.val.val.2) = ((2 : ℕ) : K)
      rw [root_flip,map_neg,LinearMap.neg_apply,neg_neg,layer_two K p.2 x,Nat.cast_ofNat]
    · simp only [units,Nat.cast_one]
      exact layer_one K p.1 x
    · let c := owner p.2 x
      change root K x.val.val.2 x.val.val.1 (-vecH K c.val.val.1 c.val.val.2) = ((1 : ℕ) : K)
      rw [root_flip,map_neg,LinearMap.neg_apply,neg_neg,Nat.cast_one]
      exact layer_one K p.2 x
  later := by
    rintro (c|c) ((x|x)|(x|x)) h hl hn
    · exact layer_later K p.1 c x x.val hl (fun e => hn (congrArg Sum.inl e)) le_rfl le_rfl
    · exact (sign_mid_r p _ (h.mp (sign_mid_l p _))).elim
    · exact layer_later K p.1 c (owner p.1 x) x.val hl (fun e => hn (congrArg Sum.inl e))
        (owner_contains p.1 x).1 (owner_contains p.1 x).2
    · exact (sign_off_r p _ (h.mp (sign_mid_l p _))).elim
    · exact (sign_mid_r p c (h.mpr (sign_mid_l p x))).elim
    · change root K x.val.val.2 x.val.val.1 (-vecH K c.val.val.1 c.val.val.2) = 0
      rw [root_flip,map_neg,LinearMap.neg_apply,neg_neg]
      exact layer_later K p.2 c x x.val hl (fun e => hn (congrArg Sum.inr e)) le_rfl le_rfl
    · exact (sign_mid_r p c (h.mpr (sign_off_l p x))).elim
    · change root K x.val.val.2 x.val.val.1 (-vecH K c.val.val.1 c.val.val.2) = 0
      rw [root_flip,map_neg,LinearMap.neg_apply,neg_neg]
      exact layer_later K p.2 c (owner p.2 x) x.val hl (fun e => hn (congrArg Sum.inr e))
        (owner_contains p.2 x).1 (owner_contains p.2 x).2
  partner := mateBoth p
  partnerSide := by
    rintro (x|x)
    · exact iff_of_true (sign_off_l p _) (sign_off_l p _)
    · exact iff_of_false (sign_off_r p _) (sign_off_r p _)
  pair := by
    rintro (x|x)
    · exact root_pair K p.1 x
    · let y := partner p.2 x
      let z := owner p.2 x
      change root K x.val.val.2 x.val.val.1 + root K y.val.val.2 y.val.val.1 =
        root K z.val.val.2 z.val.val.1
      rw [root_flip K x.val.val.1,root_flip K y.val.val.1,root_flip K z.val.val.1,← neg_add]
      exact congrArg Neg.neg (root_pair K p.2 x)

end Seaweed.Standard.Line
