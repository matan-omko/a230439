import IndexOne.LineCartan
import IndexOne.LineEntry

/-! # Opposite interval matrices for the mirrored roots -/
noncomputable section
namespace Seaweed.Standard.Line
open Family
variable (K : Type) [Field K] {r : ℕ}

theorem hm_root (i j : V r) :
    hm K (root K i j) = atom K i i - atom K j j := by
  ext a b
  change V r at a b
  rw [hm,Matrix.sub_apply]
  by_cases h : a = b
  · subst b
    rw [Matrix.diagonal_apply_eq,entry_root]
    simp [atom,unit,Fin.val_inj]
  · have hz (t : V r) : atom K t t a b = 0 := by
      rw [atom,unit,Matrix.of_apply,if_neg]
      exact fun he => h (Fin.ext (he.1.trans he.2.symm))
    rw [Matrix.diagonal_apply_ne _ h,hz,hz,sub_zero]

theorem opposite (i j : V r) :
    ⁅atom K i j,atom K j i⁆ = hm K (root K i j) := by
  have hi : i.val < size .A r := i.isLt
  have hj : j.val < size .A r := j.isLt
  rw [hm_root,Ring.lie_def]
  simp only [atom,unit_mul_unit,hi,hj,if_true,and_self]

theorem liftH_zero (a : Row r) : liftH K a 0 = 0 := Subtype.ext (hm_zero K r)

def upMid (a : Row r) (i : Mid a) : Levi K a :=
  ⟨atom K i.val.val.1 i.val.val.2,vec_mem K (a,a) (.inl i.val)⟩

def downMid (a : Row r) (i : Mid a) : Levi K a :=
  ⟨atom K i.val.val.2 i.val.val.1,vec_mem K (a,a) (.inr i.val)⟩

theorem mid_bracket (a : Row r) (i : Mid a) :
    ⁅upMid K a i,downMid K a i⁆ = liftH K a (midH K a i) :=
  Subtype.ext (opposite K _ _)

theorem mid_up (a : Row r) (i : Mid a) (u : H K r) :
    ⁅liftH K a u,upMid K a i⁆ = midα K a i u • upMid K a i :=
  Subtype.ext (hm_atom K u _ _)

theorem mid_down (a : Row r) (i : Mid a) (u : H K r) :
    ⁅liftH K a u,downMid K a i⁆ = -midα K a i u • downMid K a i := by
  apply Subtype.ext
  change ⁅hm K u,atom K i.val.val.2 i.val.val.1⁆ =
    -(entry K u i.val.val.1 - entry K u i.val.val.2) • atom K i.val.val.2 i.val.val.1
  rw [hm_atom,neg_sub]

end Seaweed.Standard.Line
end
