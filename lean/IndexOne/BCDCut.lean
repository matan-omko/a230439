import IndexOne.BCDCutVec

/-! # Support of a seaweed in the two integral level orders -/
namespace Seaweed.Standard.Fold
open Family Matrix LieSubalgebra

variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}
    (hr : X.startsAt ≤ r) (p : Pair r)

private def allowed (i j : Fin (size X r)) : Prop :=
  lv X p.1 i.val ≤ lv X p.1 j.val ∧ lv X p.2 j.val ≤ lv X p.2 i.val

private theorem outside_mul {m n : Mat K X r}
    (hm : ∀ i j, ¬ allowed X p i j → m i j = 0)
    (hn : ∀ i j, ¬ allowed X p i j → n i j = 0) {i j} (h : ¬ allowed X p i j) :
    (m * n) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : allowed X p i k
  · rw [hn k j (fun e => h ⟨hk.1.trans e.1,e.2.trans hk.2⟩), mul_zero]
  · rw [hm i k hk,zero_mul]

private def pattern : LieSubalgebra K (Mat K X r) where
  carrier := {m | ∀ i j, ¬ allowed X p i j → m i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro m n hm hn i j h
    rw [Matrix.add_apply,hm i j h,hn i j h,add_zero]
  smul_mem' := by
    intro c m hm i j h
    rw [Matrix.smul_apply,hm i j h,smul_zero]
  lie_mem' := by
    intro m n hm hn i j h
    rw [LieRing.of_associative_ring_bracket,Matrix.sub_apply,
      outside_mul K X p hm hn h,outside_mul K X p hn hm h,sub_self]

include hx hr in
theorem support (m : Sea K X p) {i j : Fin (size X r)} (hm : m.val i j ≠ 0) :
    lv X p.1 i.val ≤ lv X p.1 j.val ∧ lv X p.2 j.val ≤ lv X p.2 i.val := by
  have sub : algebra K X r p ≤ pattern K X p := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro M ((⟨s,rfl⟩|⟨s,hs,rfl⟩)|⟨s,hs,rfl⟩) i j h
    · have hn : i.val ≠ j.val := by
        intro he
        exact h (by simp [allowed,he])
      have hn' (n : ℕ) : ¬(i.val = n ∧ j.val = n) :=
        fun ⟨hi,hj⟩ => hn (hi.trans hj.symm)
      simp [Standard.diagonal,unit,hn']
    · by_contra he
      have h₁ := (positive_level K X hx hr p.1 s he).2.mpr hs
      exact h ⟨h₁.le,(positive_level K X hx hr p.2 s he).1⟩
    · change positive K X r s j i = 0
      by_contra he
      have h₂ := (positive_level K X hx hr p.2 s he).2.mpr hs
      exact h ⟨(positive_level K X hx hr p.1 s he).1,h₂.le⟩
  apply of_not_not
  intro ha
  exact hm (sub m.property i j ha)

end Seaweed.Standard.Fold
