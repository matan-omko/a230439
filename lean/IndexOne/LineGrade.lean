import IndexOne.LineEntry

/-!
# A grading Cartan element in the type A cascade span

Sum the roots from each vertex to its reflection, weighted by the reflected
vertex index. The two orientations of a mirrored pair then contribute its
positive root with coefficient equal to the length of the interval. Fixed
vertices contribute zero. The value at a vertex is its signed displacement
under reversal.
-/

noncomputable section
namespace Seaweed.Standard.Line
open Seaweed.Classical

variable (K : Type) [RCLike K] {r : ℕ}

def grading (a : Row r) : H K r :=
  ∑ i : V r, ((rev a i).val : K) • root K i (rev a i)

private theorem mirrored_mem (a : Row r) {i j : V r} (hlt : i < j) (h : rev a i = j) :
    root K i j ∈ spanA K r a :=
  Submodule.subset_span ⟨i,j,(mid_raw a i j).mpr ⟨hlt,h⟩,rfl⟩

theorem grading_mem (a : Row r) : grading K a ∈ spanA K r a := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rcases lt_trichotomy i (rev a i) with h | h | h
  · exact mirrored_mem K a h rfl
  · rw [← h,root,sub_self]
    exact Submodule.zero_mem _
  · rw [root_flip K (rev a i) i]
    exact Submodule.neg_mem _ (mirrored_mem K a h (MaskBridge.row_involutive (n := r+1) a i))

theorem grading_entry (a : Row r) (t : V r) :
    entry K (grading K a) t = ((rev a t).val : K) - (t.val : K) := by
  have hrev : Function.Involutive (rev a) := MaskBridge.row_involutive (n := r+1) a
  have hm (i : V r) : getEntry K t (root K i (rev a i)) =
      (if t = i then 1 else 0) - (if rev a t = i then 1 else 0) := by
    change entry K _ _ = _
    simp only [entry_root,hrev.eq_iff]
  change getEntry K t (grading K a) = _
  rw [grading,map_sum]
  simp only [map_smul,hm,smul_eq_mul,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib]
  simp [hrev t]

theorem grading_diff (a : Row r) (i : Edge a) :
    entry K (grading K a) i.val.1 - entry K (grading K a) i.val.2 =
      ((2 * (i.val.2.val - i.val.1.val) : ℕ) : K) := by
  have hlt : i.val.1.val < i.val.2.val := i.property.1
  have hl : Link a i.val.2 i.val.1 := by intro k hk hk'; omega
  have he := congrArg (Nat.cast : ℕ → K) (rev_sum a _ _ i.property.2 hl)
  rw [Nat.cast_add,Nat.cast_add] at he
  rw [grading_entry K,grading_entry K,Nat.cast_mul,
    Nat.cast_sub hlt.le,Nat.cast_ofNat]
  linear_combination he

end Seaweed.Standard.Line
