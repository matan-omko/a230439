import IndexOne.BCDCartan
import IndexOne.BCDFrameBase

/-!
# Explicit opposite root vectors in the doubled Levi

The transpose supplies the opposite matrix vector after the coroot
normalization. A basis element in either factor commutes with the
Cartan of the other one.
-/
noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix

section
variable (K : Type) [Field K] [CharZero K] (X : Family) (hx : X ≠ .A)
    {r : ℕ} (hr : X.startsAt ≤ r) (a : Row r) (i : Mid X a)

def upMid : Levi K X a :=
  ⟨vec K X i.val.val,vec_mem K X hx hr (a,a) i.val⟩

def downMid : Levi K X a :=
  ⟨scale K X i.val.val • (vec K X i.val.val)ᵀ,
    (algebra K X r (a,a)).smul_mem _ (neg_mem K X hx hr (a,a) i.val)⟩

theorem mid_bracket : ⁅upMid K X hx hr a i,downMid K X hx hr a i⁆.val =
    hm K X (midH K X a i) := opposite K X hx _ i.val.property.1

theorem mid_up (x : Levi K X a) (u : H K r) (h : x.val = hm K X u) :
    ⁅x,upMid K X hx hr a i⁆ = midα K X a i u • upMid K X hx hr a i := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket,h]
  exact hm_action K X hx u _ i.val.property.1

theorem mid_down (x : Levi K X a) (u : H K r) (h : x.val = hm K X u) :
    ⁅x,downMid K X hx hr a i⁆ = -midα K X a i u • downMid K X hx hr a i := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket,h]
  change ⁅hm K X u,scale K X i.val.val • (vec K X i.val.val)ᵀ⁆ =
    -midα K X a i u • (scale K X i.val.val • (vec K X i.val.val)ᵀ)
  rw [lie_smul,hm_action_neg K X hx _ _ i.val.property.1,midα_apply,smul_comm]

end

variable (K : Type) [RCLike K] (X : Family) (hx : X ≠ .A) {r : ℕ}
    (hr : X.startsAt ≤ r) (p : Pair r)

theorem triples :
    Transverse.HasTriples (coords K X hx hr p) (midH K X p.1) (midα K X p.1)
      (midH K X p.2) (midα K X p.2) := by
  have hf := cartan_fst K X hx hr p
  have hs := cartan_snd K X hx hr p
  have hz : hm K X (0 : H K r) = 0 := by simp [hm]
  constructor
  · intro i
    refine ⟨(upMid K X hx hr p.1 i,0),(downMid K X hx hr p.1 i,0),?_,?_,?_⟩
    · refine Prod.ext (Subtype.ext ?_) ?_
      · exact (mid_bracket K X hx hr p.1 i).trans (hf _ _).symm
      · change (⁅(0 : Levi K X p.2),0⁆ : Levi K X p.2) = _
        rw [lie_self]
        exact Subtype.ext (hz.symm.trans (hs _ _).symm)
    · intro a b
      rw [Prod.smul_mk,smul_zero]
      exact Prod.ext (mid_up K X hx hr p.1 i _ a (hf _ _)) (lie_zero _)
    · intro a b
      rw [Prod.smul_mk,smul_zero]
      exact Prod.ext (mid_down K X hx hr p.1 i _ a (hf _ _)) (lie_zero _)
  · intro i
    refine ⟨(0,upMid K X hx hr p.2 i),(0,downMid K X hx hr p.2 i),?_,?_,?_⟩
    · refine Prod.ext ?_ (Subtype.ext ?_)
      · change (⁅(0 : Levi K X p.1),0⁆ : Levi K X p.1) = _
        rw [lie_self]
        exact Subtype.ext (hz.symm.trans (hf _ _).symm)
      · exact (mid_bracket K X hx hr p.2 i).trans (hs _ _).symm
    · intro a b
      rw [Prod.smul_mk,smul_zero]
      exact Prod.ext (lie_zero _) (mid_up K X hx hr p.2 i _ b (hs _ _))
    · intro a b
      rw [Prod.smul_mk,smul_zero]
      exact Prod.ext (lie_zero _) (mid_down K X hx hr p.2 i _ b (hs _ _))

end Seaweed.Standard.Fold
