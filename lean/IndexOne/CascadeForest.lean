import IndexOne.CascadeRank

/-!
# Forest criterion for actual signed incidence spans

One row is full. The other ends early and contributes an interval of
pins. A possible sign on the full row can be removed by negating the last
coordinate. This preserves all pins and does not change any edge of the
shorter row. The kernel is then trivial exactly when every component meets
the pins. The dimension sum supplies the remaining edge count.
-/

namespace Seaweed.Cascade
open Cert
open scoped Classical

variable (K : Type) [Field K] {r : ℕ} {xs ys : List ℕ} {p : ℕ}

theorem anchored_iff (s : Bool) (hx : xs.sum = r) (hy : ys.sum < r) (hp : ys.sum+p ≤ r) :
    (∀ w : Fin r → K, Valid (incidence r xs 0 s) w →
      Valid (incidence r ys p false) w → w = 0) ↔ Anchored xs ys p := by
  unfold Anchored
  rw [min_eq_right (show ys.sum ≤ xs.sum by omega),max_eq_left (show ys.sum ≤ xs.sum by omega),hx]
  constructor
  · intro hz f h₁ h₂ hpin i hi
    let g : ℕ → K := fun j => if f j then 1 else 0
    let w : Fin r → K := fun j => if s = true ∧ j.val+1 = r then -g j.val else g j.val
    have hsw (j : ℕ) (hj : j < r) : switched s w j = g j := switch_twice s g hj
    have hflat {us : List ℕ} (h : JR.Flat us f) : FlatOn us g :=
      ((flat_bool us f).mpr h).map (fun b => if b then (1 : K) else 0)
    have ha : Valid (incidence r xs 0 s) w := by
      rw [valid_iff_flat (by omega)]
      exact ⟨(hflat h₁).congr (fun j hj => (hsw j (by omega)).symm),by intros; omega⟩
    have hb : Valid (incidence r ys p false) w := by
      rw [valid_iff_flat hp,switched_false]
      constructor
      · refine (hflat h₂).congr (fun j hj => ?_)
        rw [← switch_inside s (by omega),hsw _ (by omega)]
      · intro j hlow hhigh
        rw [← switched_zero s,hsw _ (by omega)]
        simp [g,hpin _ hlow hhigh]
    have hzero : g i = 0 := by
      rw [← hsw _ hi,switched_zero,hz w ha hb]
      simp [pad,hi]
    simpa [g] using hzero
  · intro ha w hvx hvy
    have fx := ((valid_iff_flat (by omega : xs.sum+0 ≤ r)).mp hvx).1
    rw [valid_iff_flat hp,switched_false] at hvy
    have fy : FlatOn ys (switched s w) :=
      hvy.1.congr fun i hi => (switch_inside s (by omega)).symm
    let nz : K → Bool := fun k => decide (k ≠ 0)
    have h := ha (nz ∘ switched s w)
      ((flat_bool _ _).mp (fx.map nz)) ((flat_bool _ _).mp (fy.map nz))
      (fun i hl hu => by simp [nz,switched_zero,hvy.2 i hl hu])
    funext i
    simpa [nz,switched_zero] using h i.val i.isLt

/-- Complementary rank of the two cascade spans agrees exactly with
the full forest criterion. This statement also covers the odd D tail. -/
theorem forest_iff (s : Bool) (hx : xs.sum = r) (hy : ys.sum < r) (hp : ys.sum+p ≤ r) :
    IsCompl (span K (incidence r xs 0 s)) (span K (incidence r ys p false)) ↔
      Forest xs ys p := by
  rw [compl_iff,anchored_iff K s hx hy hp,incidence_rk K s (by omega),incidence_rk K false hp,
    Forest,max_eq_left (show ys.sum ≤ xs.sum by omega),hx,add_zero,add_assoc]

end Seaweed.Cascade
