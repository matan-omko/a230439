import IndexOne.CascadeForest
import IndexOne.ClassicalRows
import IndexOne.PinForest

/-!
# Type B and C from actual complementary spans

The two rows are read independently from simple-root indicators. Common
pins force a nonzero intersection. With two full rows and equal signs
they share a nonzero annihilator. Exactly one full row remains, where
the invariant-colouring proof identifies complementarity with reduction.
-/

namespace Seaweed.Classical
open RootBits Cascade Cert

variable {r : ℕ} {xs ys : List ℕ} {p q : ℕ} {s t : Bool}

private theorem pin_mem {d : ℕ} (i : Fin r)
    (hx : d + xs.sum ≤ i.val) (hx' : i.val < d + xs.sum + p) :
    Atom.pin i ∈ rowAt r d xs p s := by
  induction xs generalizing d with
  | nil =>
    rw [rowAt]
    exact ⟨i,by simpa using hx,by simpa using hx',rfl⟩
  | cons x xs ih =>
    rw [rowAt]
    rw [List.sum_cons] at hx hx'
    exact Set.mem_union_right _ (ih (by omega) (by omega))

/-- Two rows containing the same pin cannot be complementary. -/
theorem pin_overlap (i : Fin r) (hx : xs.sum ≤ i.val) (hx' : i.val < xs.sum + p)
    (hy : ys.sum ≤ i.val) (hy' : i.val < ys.sum + q) :
    ¬ IsCompl (span ℚ (incidence r xs p s)) (span ℚ (incidence r ys q t)) := by
  have ha : Atom.pin i ∈ incidence r xs p s := pin_mem i (by simpa using hx) (by simpa using hx')
  have hb : Atom.pin i ∈ incidence r ys q t := pin_mem i (by simpa using hy) (by simpa using hy')
  let f := Atom.form ℚ (.pin i)
  have hf : f ∈ span ℚ (incidence r xs p s) ⊓ span ℚ (incidence r ys q t) :=
    ⟨Submodule.subset_span ⟨_,ha,rfl⟩,Submodule.subset_span ⟨_,hb,rfl⟩⟩
  intro hc
  rw [disjoint_iff.mp hc.disjoint, Submodule.mem_bot] at hf
  have he := LinearMap.congr_fun hf (fun _ => (1 : ℚ))
  exact one_ne_zero he

private theorem flat_one (xs : List ℕ) : FlatOn xs (fun _ => (1 : ℚ)) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨fun _ _ => rfl, ih⟩

/-- Negating the last coordinate when needed makes the constant-one
function a common nonzero solution on two unpinned rows with equal signs. -/
theorem full_same_sign (hr : 0 < r) (hx : xs.sum = r) (hy : ys.sum = r) (s : Bool) :
    ¬ IsCompl (span ℚ (incidence r xs 0 s)) (span ℚ (incidence r ys 0 s)) := by
  let w (j : Fin r) := if s = true ∧ j.val+1 = r then (-1 : ℚ) else 1
  have hw {zs : List ℕ} (h : zs.sum = r) : Valid (incidence r zs 0 s) w := by
    rw [valid_iff_flat (by omega)]
    refine ⟨(flat_one zs).congr ?_,fun i hi hi' => (by omega)⟩
    intro i hi
    exact (switch_twice s (fun _ => (1 : ℚ)) (by omega : i < r)).symm
  intro hc
  have he := (compl_iff ℚ _ _).mp hc
  have h := congrFun (he.1 w (hw hx) (hw hy)) ⟨0,hr⟩
  simp only [w, Pi.zero_apply] at h
  split at h <;> norm_num at h

private theorem bc_full_short (hxpos : ∀ i ∈ xs, 0 < i) (hypos : ∀ i ∈ ys, 0 < i)
    (hx : xs.sum = r) (hy : ys.sum < r) :
    IsCompl (span ℚ (incidence r xs (r-xs.sum) false))
      (span ℚ (incidence r ys (r-ys.sum) false)) ↔
      max xs.sum ys.sum = r ∧ TypeC.accepts r xs ys = true := by
  have hg : gap xs.sum ys.sum = r - ys.sum := by unfold gap; omega
  rw [show r-xs.sum = 0 by omega,forest_iff ℚ false hx hy (by omega),
    c_forest hxpos hypos (by omega) (by omega),hg]
  simp [show max xs.sum ys.sum = r by omega]

theorem bc_lists (hr : 0 < r) (hxpos : ∀ i ∈ xs, 0 < i) (hypos : ∀ i ∈ ys, 0 < i)
    (hx : xs.sum ≤ r) (hy : ys.sum ≤ r) :
    IsCompl (span ℚ (incidence r xs (r-xs.sum) false))
      (span ℚ (incidence r ys (r-ys.sum) false)) ↔
      max xs.sum ys.sum = r ∧ TypeC.accepts r xs ys = true := by
  rcases hx.eq_or_lt with hx|hx <;> rcases hy.eq_or_lt with hy|hy
  · have ha : TypeC.accepts r xs ys ≠ true := by
      intro h
      have hz := c_no_common h (List.prefix_refl xs) (List.prefix_refl ys) (hx.trans hy.symm)
      omega
    rw [show r-xs.sum = 0 by omega,show r-ys.sum = 0 by omega]
    exact iff_of_false (full_same_sign hr hx hy false) (fun h => ha h.2)
  · exact bc_full_short hxpos hypos hx hy
  · rw [isCompl_comm,max_comm,JR.C_swap]
    exact bc_full_short hypos hxpos hy hx
  · exact iff_of_false (pin_overlap ⟨r-1,by omega⟩ (by simpa using Nat.le_sub_one_of_lt hx)
      (by simp; omega) (by simpa using Nat.le_sub_one_of_lt hy) (by simp; omega))
      (fun h => by omega)

/-- In every positive rank the complementary-span criterion on arbitrary
omitted-root bits agrees with the unsplit head reduction in B and C. -/
theorem bc_rank {n : ℕ} (hn : 0 < n) (p : TypeB.Pair n) :
    Cascade.idx ℚ (bc n) p.1 p.2 = 0 ↔ RootBits.Test n p := by
  rw [idx_zero_iff]
  unfold bc bcRow Test
  exact bc_lists hn parts_pos parts_pos
    (by simpa using blocks_le (List.ofFn p.1)) (by simpa using blocks_le (List.ofFn p.2))

end Seaweed.Classical
