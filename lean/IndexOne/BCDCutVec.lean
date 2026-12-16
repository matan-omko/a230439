import IndexOne.BCDCutLevel

/-! # Each root vector is homogeneous in every omitted-root grading -/
namespace Seaweed.Standard.Fold
open Family Matrix

variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}

private theorem unit_coords (u v : ℕ) (i j : Fin (size X r))
    (h : unit K X r u v i j ≠ 0) : i.val = u ∧ j.val = v := by
  by_contra hn
  exact h (by simp [unit,hn])

private theorem either_sub {x y : K} (h : x - y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
  by_contra! hn
  exact h (by simp [hn])

private theorem either_add {x y : K} (h : x + y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
  by_contra! hn
  exact h (by simp [hn])

include hx in
theorem vec_level (a : Row r) (t : Tag r) (ht : Valid X t)
    {i j : Fin (size X r)} (hm : vec K X t i j ≠ 0) :
    lv X a i.val - lv X a j.val = lv X a (pivot X t).1 - lv X a (pivot X t).2 := by
  cases t with
  | diff x y =>
    simp only [vec,Matrix.sub_apply] at hm
    rcases either_sub K hm with h|h
    · obtain ⟨hi,hj⟩ := unit_coords K X _ _ i j h
      rw [hi,hj]
      rfl
    · obtain ⟨hi,hj⟩ := unit_coords K X _ _ i j h
      simp only [pivot,hi,hj,lv_mirror X hx a x.isLt,lv_mirror X hx a y.isLt]
      omega
  | plus x y =>
    have hc : unit K X r x (mirror X r y) i j ≠ 0 ∨ unit K X r y (mirror X r x) i j ≠ 0 := by
      rw [vec] at hm
      split at hm
      · rw [Matrix.add_apply] at hm
        exact either_add K hm
      · rw [Matrix.sub_apply] at hm
        exact either_sub K hm
    rcases hc with h|h
    · obtain ⟨hi,hj⟩ := unit_coords K X _ _ i j h
      rw [hi,hj]
      rfl
    · obtain ⟨hi,hj⟩ := unit_coords K X _ _ i j h
      simp only [pivot,hi,hj,lv_mirror X hx a x.isLt,lv_mirror X hx a y.isLt]
      omega
  | tip x =>
    rcases (show X = .B ∨ X = .C from ht) with rfl | rfl
    · simp only [vec,reduceCtorEq,if_false,Matrix.sub_apply] at hm
      rcases either_sub K hm with h|h
      · obtain ⟨hi,hj⟩ := unit_coords K .B _ _ i j h
        rw [hi,hj]
        rfl
      · obtain ⟨hi,hj⟩ := unit_coords K .B _ _ i j h
        simp only [pivot,reduceCtorEq,if_false,hi,hj,lv_middle,lv_mirror .B hx a x.isLt]
        omega
    · simp only [vec,if_true] at hm
      obtain ⟨hi,hj⟩ := unit_coords K .C _ _ i j hm
      rw [hi,hj]
      rfl

private theorem path_single (a : Row r) (x : Fin r) :
    path a x.val (x.val + 1) ↔ a x = false := by
  constructor
  · intro h
    exact h x le_rfl (Nat.lt_succ_self _)
  · intro h y hy hy'
    rwa [show y = x by omega]

private theorem path_empty (a : Row r) (i : ℕ) : path a i i := by
  intro k h g
  omega

include hx in
theorem simple_tag (hr : X.startsAt ≤ r) (x : Fin r) :
    ∃ t : Tag r, Valid X t ∧ positive K X r x = vec K X t ∧
      ∀ a : Row r, On X a t ↔ a x = false := by
  by_cases h : x.val+1 = r
  · cases X with
    | A => contradiction
    | B =>
      refine ⟨.tip x, Or.inl rfl, ?_, fun a => ?_⟩
      · simp [positive,vec,h,mirror,size,show 2*r-r = r by omega]
      · rw [← path_single,h]
        rfl
    | C =>
      refine ⟨.tip x, Or.inr rfl, ?_, fun a => ?_⟩
      · simp [positive,vec,h]
      · rw [← path_single,h]
        rfl
    | D =>
      have hr' : 2 ≤ r := hr
      let y : Fin r := ⟨r-2,by omega⟩
      refine ⟨.plus y x,show y < x by change r-2 < x.val;omega,?_,fun a => ?_⟩
      · simp [positive,vec,h,y]
      · rw [← path_single]
        simp only [On, if_true,y,path_empty,h,true_or,and_true,true_and]
        rw [show r-1 = x.val by omega]
  · let y : Fin r := ⟨x.val+1,by omega⟩
    refine ⟨.diff x y,show x < y from Nat.lt_succ_self _,?_,fun a => path_single a x⟩
    simp [positive,hx,h,vec,y]

include hx in
theorem positive_level (hr : X.startsAt ≤ r) (a : Row r) (x : Fin r)
    {i j : Fin (size X r)} (hm : positive K X r x i j ≠ 0) :
    lv X a j.val ≤ lv X a i.val ∧ (lv X a i.val = lv X a j.val ↔ a x = false) := by
  obtain ⟨t,ht,he,h⟩ := simple_tag K X hx hr x
  rw [he] at hm
  have hv := vec_level K X hx a t ht hm
  have hp := pivot_level X hx hr a t ht
  rw [← h,← hp.2]
  have hs := hp.1
  omega

end Seaweed.Standard.Fold
