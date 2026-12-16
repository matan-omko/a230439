import IndexOne.BCDFrameBase
import IndexOne.BCDLiteral
import IndexOne.BCDPath

/-! # The orthogonal Cartan frame of the two-sided index bound -/
noncomputable section
namespace Seaweed.Standard.Fold
open Module Family Seaweed.Classical

variable (K : Type) [Field K] [CharZero K] (X : Family) (hx : X ≠ .A)
  {r : ℕ} (hr : X.startsAt ≤ r) (a : Row r)

include hx hr in
theorem mid_span : Submodule.span K (Set.range (midH K X a)) = Family.spans K X r a := by
  rw [← CascadeLimit.literal_span K X r a, literal_eq K X hx hr a]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val.val,i.property,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,h,rfl⟩
    let i : Mid X a :=
      ⟨⟨t,(inRow_iff X hx hr a t).mp (center_mem X hx hr a t h)⟩,h⟩
    have hm : coeff K X t • root K X t ∈ Submodule.span K (Set.range (midH K X a)) :=
      Submodule.subset_span ⟨i,rfl⟩
    have h' := Submodule.smul_mem _ (coeff K X t)⁻¹ hm
    rwa [inv_smul_smul₀ (coeff_ne K X t)] at h'

theorem mid_evaluate (i j : Mid X a) :
    midα K X a i (midH K X a j) = (hit X i.val.val j.val.val : K) := by
  rw [midα_apply,midH,readVec_corH K X _ j.val.property.1,root_cor]

include hx hr in
theorem frame (ort : Orthogonal X (Center X a)) :
    Weyl.Frame (cartPair K r) (Family.spans K X r a) (midH K X a) (midα K X a) := by
  constructor
  · exact mid_span K X hx hr a
  · intro i j h
    have hn : i.val.val ≠ j.val.val := fun he => h (Subtype.ext (Subtype.ext he))
    rw [mid_pair,LinearMap.smul_apply,mid_evaluate,ort _ _ i.property j.property hn,
      Int.cast_zero,smul_zero]
  · intro i
    exact ⟨(coeff K X i.val.val)⁻¹,by
      rw [mid_pair,inv_smul_smul₀ (coeff_ne K X i.val.val)]⟩
  · intro i
    rw [mid_evaluate,hit_self X _ i.val.property.1]
    norm_num

end Seaweed.Standard.Fold
