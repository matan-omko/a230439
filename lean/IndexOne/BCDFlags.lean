import IndexOne.BCDPattern

/-! # Stabilizers of the positive level flag

For the split classical form, skew-adjointness reflects a matrix entry
across the anti-diagonal. For antisymmetric levels it therefore suffices
to require preservation of the positive part of the level flag.
-/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix

variable (K : Type) [Field K] (X : Family) {r : ℕ}

/-- The coordinate subspace supported at levels at least `t`. -/
def flag (w : Point X r → ℤ) (t : ℤ) : Submodule K (Point X r → K) where
  carrier := {x | ∀ i, w i < t → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro c x hx i hi
    rw [Pi.smul_apply,hx i hi,smul_zero]

theorem mem_flag (w : Point X r → ℤ) (t : ℤ) (x : Point X r → K) :
    x ∈ flag K X w t ↔ ∀ i, w i < t → x i = 0 := Iff.rfl

theorem flag_antitone (w : Point X r → ℤ) : Antitone (flag K X w) :=
  fun _ _ h _ hx i hi => hx i (hi.trans_le h)

/-- Preservation of every positive step by the natural matrix action. -/
def Stabilizes (w : Point X r → ℤ) (m : Mat K X r) : Prop :=
  ∀ t : ℤ, 0 < t → ∀ x ∈ flag K X w t, m *ᵥ x ∈ flag K X w t

private theorem vanishes_of_stabilizes (w : Point X r → ℤ) (m : Mat K X r)
    (hs : Stabilizes K X w m) (i j : Point X r) (hj : 0 < w j) (hl : w i < w j) :
    m i j = 0 := by
  have hx : Pi.single j (1 : K) ∈ flag K X w (w j) := by
    intro k hk
    exact Pi.single_eq_of_ne (show k ≠ j by rintro rfl; omega) _
  have h := hs (w j) hj _ hx i hl
  simpa using h

theorem mem_flag_stab (w : Point X r → ℤ) (hw : ∀ i, w i.rev = -w i) (m : Mat K X r) :
    m ∈ flagAlgebra K X w ↔
      mᵀ * formM K X r + formM K X r * m = 0 ∧ Stabilizes K X w m := by
  constructor
  · rw [mem_flagAlgebra]
    rintro ⟨h,he⟩
    refine ⟨h,fun t _ x hx i hi => ?_⟩
    simp only [mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hm : m i j = 0
    · rw [hm,zero_mul]
    rw [hx j ((he i j hm).trans_lt hi),mul_zero]
  rintro ⟨hf,hs⟩
  have h := (skew_iff_form K X m).mpr hf
  refine ⟨h,fun i j hl => ?_⟩
  by_cases hj : 0 < w j
  · exact vanishes_of_stabilizes K X w m hs i j hj hl
  have hz := vanishes_of_stabilizes K X w m hs j.rev i.rev
    (by rw [hw]; omega) (by rw [hw,hw]; omega)
  have e := congrArg (fun z : Mat K X r => z i j) h
  change adj K X r m i j = (-m) i j at e
  rw [adj_apply,hz,mul_zero,Matrix.neg_apply] at e
  exact neg_eq_zero.mp e.symm

end Seaweed.Standard.Fold
