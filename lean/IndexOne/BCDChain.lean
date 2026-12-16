import IndexOne.BCDPartners
import IndexOne.BCDLabels
import IndexOne.CascadeLimitReindex

/-! # Signed cascade filtration for all three matrix models -/
noncomputable section
namespace Seaweed.Standard.Fold
open Family CascadeLimit
variable (K : Type) [Field K] [CharZero K] (X : Family) (hx : X ≠ .A)
    {r : ℕ} (hr : X.startsAt ≤ r) (a : Row r)

omit [CharZero K] in
theorem mid_two (x : Mid X a) :
    root K X x.val.val (cor K X x.val.val) = 2 := by
  rw [root_cor,hit_self X _ x.val.property.1]
  norm_num

theorem off_one (x : Off X a) :
    root K X x.val.val (cor K X (owner K X hx hr a x).val.val) = 1 := by
  rw [root_cor,(matching K X hx hr a x).2.1,Int.cast_one]

omit [CharZero K] in
include hx in
theorem mid_zero (c x : Mid X a) (h : c ≠ x) :
    root K X x.val.val (cor K X c.val.val) = 0 := by
  rw [root_cor,orthogonal X hx a _ _ x.property c.property
    (fun he => h (Subtype.ext (Subtype.ext he.symm))),Int.cast_zero]

theorem off_zero (c : Mid X a) (x : Off X a)
    (h : lvl c.val.val ≤ lvl (owner K X hx hr a x).val.val)
    (hn : c ≠ owner K X hx hr a x) :
    root K X x.val.val (cor K X c.val.val) = 0 := by
  rw [root_cor,(matching K X hx hr a x).2.2.2.1 _ c.property h
    (fun he => hn (Subtype.ext (Subtype.ext he))),Int.cast_zero]

variable (p : Pair r)

def owners : Offs X p → Mids X p :=
  Sum.map (owner K X hx hr p.1) (owner K X hx hr p.2)
def mates : Equiv.Perm (Offs X p) :=
  Equiv.sumCongr (partner K X hx hr p.1) (partner K X hx hr p.2)
def layerNo : Mids X p → ℕ := Sum.elim (fun t => lvl t.val.val) (fun t => lvl t.val.val)
def directed : Mids X p → Fin r → K :=
  Sum.elim (fun t => cor K X t.val.val) (fun t => -cor K X t.val.val)
def intHeight : Signed X p → ℤ :=
  Sum.elim (fun t => evalZ X t.val (heights r)) (fun t => -evalZ X t.val (heights r))
def ht := intHeight X p ∘ ungroup X p

theorem ht_pos (x : Pos X p.1) : 0 < intHeight X p (.inl x) :=
  height_pos X x.val x.property.1
theorem ht_neg (x : Pos X p.2) : intHeight X p (.inr x) < 0 :=
  neg_neg_of_pos (height_pos X x.val x.property.1)
theorem ml (x : Mid X p.1) : 0 < ht X p (.inl (.inl x)) := ht_pos X p x.val
theorem mr (x : Mid X p.2) : ¬0 < ht X p (.inl (.inr x)) := not_lt_of_gt (ht_neg X p x.val)
theorem ol (x : Off X p.1) : 0 < ht X p (.inr (.inl x)) := ht_pos X p x.val
theorem oright (x : Off X p.2) : ¬0 < ht X p (.inr (.inr x)) := not_lt_of_gt (ht_neg X p x.val)

omit [CharZero K] in
theorem measure (x : Signed X p) :
    signedRoot K X p x (fun i => (heights r i : K)) = (intHeight X p x : K) := by
  rcases x with x | x
  · exact root_int K X _ _
  · simp only [signedRoot,intHeight,Sum.elim_inr,LinearMap.neg_apply,root_int,Int.cast_neg]

set_option maxHeartbeats 1600000 in
def signedChain : Chain K r (Mids X p) (Offs X p) where
  root := signedRoot K X p ∘ ungroup X p
  distinct := (signedRoot_injective K X p).comp (ungroup_bijective X p).1
  ht := ht X p
  regular := by
    intro x
    unfold ht
    rw [Function.comp_apply]
    rcases ungroup X p x with u|u
    · exact (ht_pos X p u).ne'
    · exact (ht_neg X p u).ne
  heightVec := fun i => (heights r i : K)
  height := fun x => measure K X p (ungroup X p x)
  owner := owners K X hx hr p
  level := layerNo X p
  coroot := directed K X p
  sameSide := by
    rintro (x|x|x)
    · exact Iff.rfl
    · exact iff_of_true (ml X p _) (ol X p _)
    · exact iff_of_false (mr X p _) (oright X p _)
  own := by
    rintro ((x|x)|(x|x)) <;>
      simp only [Function.comp_apply,ungroup,Sum.elim_inl,Sum.elim_inr,midEdge,offEdge,
        signedRoot,Sum.map_inl,Sum.map_inr,layer,owners,id_eq,directed,units,LinearMap.neg_apply,
        map_neg,neg_neg,Nat.cast_ofNat,Nat.cast_one]
    · exact mid_two K X p.1 x
    · exact mid_two K X p.2 x
    · exact off_one K X hx hr p.1 x
    · exact off_one K X hx hr p.2 x
  later := by
    rintro (c|c) ((x|x)|(x|x)) h hl hn
    · exact mid_zero K X hx p.1 c x (fun e => hn (congrArg Sum.inl e))
    · exact (mr X p x (h.mp (ml X p c))).elim
    · exact off_zero K X hx hr p.1 c x hl (fun e => hn (congrArg Sum.inl e))
    · exact (oright X p x (h.mp (ml X p c))).elim
    · exact (mr X p c (h.mpr (ml X p x))).elim
    · change (-root K X x.val.val) (-cor K X c.val.val) = 0
      rw [LinearMap.neg_apply,map_neg,neg_neg]
      exact mid_zero K X hx p.2 c x (fun e => hn (congrArg Sum.inr e))
    · exact (mr X p c (h.mpr (ol X p x))).elim
    · change (-root K X x.val.val) (-cor K X c.val.val) = 0
      rw [LinearMap.neg_apply,map_neg,neg_neg]
      exact off_zero K X hx hr p.2 c x hl (fun e => hn (congrArg Sum.inr e))
  partner := mates K X hx hr p
  partnerSide := by
    rintro (x|x)
    · exact iff_of_true (ol X p _) (ol X p _)
    · exact iff_of_false (oright X p _) (oright X p _)
  pair := by
    rintro (x|x)
    · exact (matching K X hx hr p.1 x).2.2.2.2.2.1
    · let y := other K X hx hr p.2 x
      let z := owner K X hx hr p.2 x
      change -root K X x.val.val + -root K X y.val.val = -root K X z.val.val
      rw [← neg_add]
      exact congrArg Neg.neg (matching K X hx hr p.2 x).2.2.2.2.2.1

def sortRoots : Labels K X r p ⊕ Offs X p ≃ Signed X p :=
  (Equiv.sumCongr (labels K X hx hr p) (Equiv.refl _)).trans (grouped X p)

def layers : Chain K r (Labels K X r p) (Offs X p) :=
  (signedChain K X hx hr p).reindex (labels K X hx hr p)

end Seaweed.Standard.Fold
