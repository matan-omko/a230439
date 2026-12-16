import IndexOne.BCDSkewBasic
import IndexOne.BCDCutLevel

/-! # Antisymmetry of the levels on the full coordinate set -/

namespace Seaweed.Standard.Fold
open Family

theorem lv_rev (X : Family) (hx : X ≠ .A) {r : ℕ} (a : Row r) (i : Point X r) :
    lv X a i.rev.val = -lv X a i.val := by
  by_cases hi : i.val < r
  · rw [← mirror_rev,lv_mirror X hx a hi]
  by_cases hj : i.rev.val < r
  · have h := lv_mirror X hx a hj
    rw [mirror_rev,Fin.rev_rev] at h
    rw [h,neg_neg]
  have hb : X = .B ∧ i.val = r ∧ i.rev.val = r := by
    have hi' := i.isLt
    cases X <;> simp [size,Fin.val_rev] at * <;> omega
  obtain ⟨rfl,h,k⟩ := hb
  rw [h,k,lv_middle,neg_zero]

end Seaweed.Standard.Fold
