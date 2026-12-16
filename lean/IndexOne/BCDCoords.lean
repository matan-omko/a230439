import IndexOne.BCDBase

/-!
# Independent coordinates of the signed classical matrix units

Each allowed root has a single distinguished entry above the diagonal.
The transpose and toral entries give the remaining coordinates.
-/
noncomputable section
namespace Seaweed.Standard.Fold
open Module Family Matrix

variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}

def getAt (i j : ℕ) : Dual K (Mat K X r) where
  toFun m := get K X m i j
  map_add' m n := by unfold get; split_ifs <;> simp
  map_smul' c m := by unfold get; split_ifs <;> simp

def readAt (t : Tag r) : Dual K (Mat K X r) :=
  getAt K X (pivot X t).1 (pivot X t).2

def evalAt (p : Pair r) : Fin r ⊕ Signed X p → Dual K (Mat K X r)
  | .inl i => getAt K X i.val i.val
  | .inr (.inl t) => readAt K X t.val
  | .inr (.inr t) => (readAt K X t.val).comp (Matrix.transposeLinearEquiv _ _ K K).toLinearMap

theorem get_trans (m : Mat K X r) (i j : ℕ) : get K X mᵀ i j = get K X m j i := by
  unfold get
  split_ifs <;> rfl

include hx

theorem pivot_lt (t : Tag r) (ht : Valid X t) :
    (pivot X t).1 < (pivot X t).2 ∧ (pivot X t).2 < size X r := by
  cases X <;> try contradiction
  all_goals cases t <;> simp [Valid] at ht <;> simp [pivot,mirror,size] <;> omega

theorem vec_upper (t : Tag r) (ht : Valid X t) (i j : ℕ) (h : j ≤ i) :
    get K X (vec K X t) i j = 0 := by
  unfold get
  split_ifs <;> try rfl
  cases t <;> cases X <;>
    simp [Valid] at ht <;>
    first | contradiction | simp (disch := omega) [vec,mirror,size,unit,if_neg]

theorem get_diagonal (i j : Fin r) :
    get K X (diagonal K X r j) i i = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    cases X <;> first | contradiction | simp (disch := omega)
      [diagonal,mirror,size,unit,get,if_neg,if_pos,dif_pos]
  · have h' : i.val ≠ j.val := mt Fin.ext h
    cases X <;> first | contradiction | simp (disch := omega)
      [diagonal,mirror,size,unit,get,h',h,if_neg,dif_pos]

omit hx in
theorem get_diag_off (i : Fin r) (j k : ℕ) (h : j ≠ k) :
    get K X (diagonal K X r i) j k = 0 := by
  unfold get
  split_ifs <;> simp (disch := omega) [diagonal,unit,if_neg]

set_option maxHeartbeats 1200000 in
theorem read_vec (x y : Tag r) (hx' : Valid X x) (hy : Valid X y) :
    read K X (vec K X y) x = if x = y then 1 else 0 := by
  obtain ⟨h₁,h₂⟩ := pivot_lt X hx x hx'
  rw [read,get,dif_pos (lt_trans h₁ h₂),dif_pos h₂]
  by_cases he : x = y
  · subst y
    cases x <;> cases X <;>
      simp [Valid] at hx' <;>
      first | contradiction | simp (disch := omega) [pivot,vec,unit,mirror,size,if_neg,if_pos]
  rw [if_neg he]
  cases x <;> cases y <;> cases X <;>
    simp [Valid] at hx' hy <;>
    simp only [Tag.diff.injEq,Tag.plus.injEq,Tag.tip.injEq,reduceCtorEq] at he <;>
    first | contradiction | simp (disch := omega) [pivot,vec,unit,mirror,size,if_neg]


theorem vec_ne (t : Tag r) (ht : Valid X t) : vec K X t ≠ 0 := by
  have h := read_vec K X hx t t ht ht
  intro he
  rw [he,if_pos rfl] at h
  change readAt K X t 0 = 1 at h
  exact zero_ne_one ((map_zero _).symm.trans h)

theorem read_zero (x y : Tag r) (hi : Valid X x) (hj : Valid X y) :
    read K X (vec K X y)ᵀ x = 0 := by
  rw [read,get_trans]
  exact vec_upper K X hx y hj _ _ (pivot_lt X hx x hi).1.le

theorem read_diag (x : Tag r) (hi : Valid X x) (j : Fin r) :
    read K X (diagonal K X r j) x = 0 :=
  get_diag_off K X j _ _ (pivot_lt X hx x hi).1.ne

variable (hr : X.startsAt ≤ r) (p : Pair r)
include hr

theorem eval_basis (i j : Fin r ⊕ Signed X p) [Decidable (i = j)] :
    evalAt K X p i (basisVec K X p j) = if i = j then 1 else 0 := by
  have _ := hr
  have he (i : Fin r) : (diagonal K X r i)ᵀ = diagonal K X r i :=
    cartan_transpose (Submodule.subset_span ⟨i,rfl⟩)
  rcases i with i|i|i <;> rcases j with j|j|j <;>
    simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,ite_false]
  · exact get_diagonal K X hx i j
  · exact vec_upper K X hx j.val j.property.1 i i le_rfl
  · change get K X (vec K X j.val)ᵀ i i = _
    rw [get_trans,vec_upper K X hx j.val j.property.1 i i le_rfl]
  · exact read_diag K X hx i.val i.property.1 j
  · simpa [Subtype.val_inj] using read_vec K X hx i.val j.val i.property.1 j.property.1
  · exact read_zero K X hx i.val j.val i.property.1 j.property.1
  · change read K X (diagonal K X r j)ᵀ i.val = _
    rw [he]
    exact read_diag K X hx i.val i.property.1 j
  · exact read_zero K X hx i.val j.val i.property.1 j.property.1
  · change read K X (vec K X j.val)ᵀᵀ i.val = _
    rw [transpose_transpose]
    simpa [Subtype.val_inj] using read_vec K X hx i.val j.val i.property.1 j.property.1

theorem independent : LinearIndependent K (basisVec K X p) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h := congrArg (evalAt K X p i) hc
  simpa only [map_sum,map_smul,eval_basis K X hx hr,map_zero,smul_eq_mul, mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true] using h

end Seaweed.Standard.Fold
