import IndexOne.BCDBasis
import IndexOne.BCDDoubleBase

/-! # Level projections onto classical Levi subalgebras -/
noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix
variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ} (hr : X.startsAt ≤ r)

def clip (a : Row r) (m : Mat K X r) : Mat K X r :=
  Matrix.of fun i j => if lv X a i.val = lv X a j.val then m i j else 0

theorem clip_eq (a : Row r) (m : Mat K X r) {i j : Point X r}
    (h : lv X a i.val = lv X a j.val) : clip K X a m i j = m i j := by simp [clip,h]

theorem clip_ne (a : Row r) (m : Mat K X r) {i j : Point X r}
    (h : lv X a i.val ≠ lv X a j.val) : clip K X a m i j = 0 := by simp [clip,h]

def clipLinear (a : Row r) : Mat K X r →ₗ[K] Mat K X r where
  toFun := clip K X a
  map_add' x y := by
    ext i j
    by_cases h : lv X a i.val = lv X a j.val <;> simp [clip,h]
  map_smul' c x := by
    ext i j
    by_cases h : lv X a i.val = lv X a j.val <;> simp [clip,h]

theorem clip_transpose (a : Row r) (m : Mat K X r) : clip K X a mᵀ = (clip K X a m)ᵀ := by
  ext i j
  simp [clip,eq_comm]

theorem readH_clip (a : Row r) (m : Mat K X r) : readH K X (clip K X a m) = readH K X m := by
  simp [readH,clip]

theorem clip_diag (a : Row r) (i : Fin r) :
    clip K X a (Standard.diagonal K X r i) = Standard.diagonal K X r i := by
  ext x y
  by_cases h : x = y
  · subst y
    exact clip_eq K X a _ rfl
  have hn (n : ℕ) : ¬(x.val = n ∧ y.val = n) := fun ⟨u,v⟩ => h (Fin.ext (u.trans v.symm))
  simp [clip, Standard.diagonal,unit,hn]

include hx hr

theorem read_clip (a : Row r) (m : Mat K X r) (t : Tag r) (ht : Valid X t) [Decidable (On X a t)] :
    read K X (clip K X a m) t = if On X a t then read K X m t else 0 := by
  have h := pivot_lt X hx t ht
  rw [read,get,dif_pos (h.1.trans h.2),dif_pos h.2,clip,Matrix.of_apply]
  dsimp only
  simp only [(pivot_level X hx hr a t ht).2]
  rw [read,get,dif_pos (h.1.trans h.2),dif_pos h.2]

theorem clip_vec (a : Row r) (t : Tag r) (ht : Valid X t) [Decidable (On X a t)] :
    clip K X a (vec K X t) = if On X a t then vec K X t else 0 := by
  ext i j
  by_cases h : vec K X t i j = 0
  · split <;> simp [clip,h]
  have he : lv X a i.val = lv X a j.val ↔ On X a t := by
    rw [← sub_eq_zero,vec_level K X hx a t ht h,sub_eq_zero]
    exact (pivot_level X hx hr a t ht).2
  by_cases ho : On X a t
  · rw [if_pos ho,clip_eq K X _ _ (he.mpr ho)]
  · rw [if_neg ho,clip_ne K X _ _ (he.not.mpr ho),Matrix.zero_apply]

variable [CharZero K] (p : Pair r)

theorem clip_mem (a : Row r) (m : Sea K X p) : clip K X a m.val ∈ algebra K X r (a,a) := by
  classical
  obtain ⟨m,hm⟩ := m
  have hs : m ∈ Submodule.span K (Set.range (basisVec K X p)) := by
    rw [span_eq K X hx hr p]
    exact hm
  change clipLinear K X a m ∈ _
  clear hm
  induction hs using Submodule.span_induction with
  | mem m h =>
    change clip K X a m ∈ _
    rcases h with ⟨i|t|t,rfl⟩
    · change clip K X a (Standard.diagonal K X r i) ∈ _
      rw [clip_diag]
      exact diagonal_mem K X r _ _
    · change clip K X a (vec K X t.val) ∈ _
      rw [clip_vec K X hx hr _ _ t.property.1]
      split
      · rename_i h
        exact vec_mem K X hx hr (a,a) ⟨_,t.property.1,h⟩
      · exact LieSubalgebra.zero_mem _
    · change clip K X a (vec K X t.val)ᵀ ∈ _
      rw [clip_transpose,clip_vec K X hx hr _ _ t.property.1]
      split
      · rename_i h
        exact Fold.neg_mem K X hx hr (a,a) ⟨_,t.property.1,h⟩
      · rw [transpose_zero]
        exact LieSubalgebra.zero_mem _
  | zero => rw [map_zero]; exact LieSubalgebra.zero_mem _
  | add _ _ _ _ h g => rw [map_add]; exact LieSubalgebra.add_mem _ h g
  | smul c _ _ h => rw [map_smul]; exact LieSubalgebra.smul_mem _ c h

omit [CharZero K] in
theorem clip_mul {a : Row r} (ha : a = p.1 ∨ a = p.2) (m n : Sea K X p) :
    clip K X a (m.val * n.val) = clip K X a m.val * clip K X a n.val := by
  ext i j
  simp only [clip, Matrix.of_apply,Matrix.mul_apply,Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hm : m.val i k = 0
  · simp [hm]
  by_cases hn : n.val k j = 0
  · simp [hn]
  have h₁ := support K X hx hr p m hm
  have h₂ := support K X hx hr p n hn
  rcases ha with rfl|rfl <;> split_ifs <;> first | rfl | omega | simp

omit [CharZero K] in
theorem clip_lie {a : Row r} (ha : a = p.1 ∨ a = p.2) (m n : Sea K X p) :
    clip K X a (⁅m.val,n.val⁆) = ⁅clip K X a m.val,clip K X a n.val⁆ := by
  rw [LieRing.of_associative_ring_bracket,LieRing.of_associative_ring_bracket]
  change clipLinear K X a _ = _
  rw [map_sub]
  exact congrArg₂ (· - ·) (clip_mul K X hx hr p ha m n) (clip_mul K X hx hr p ha n m)

end Seaweed.Standard.Fold
