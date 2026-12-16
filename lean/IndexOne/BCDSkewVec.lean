import IndexOne.BCDSkewBasic

/-! # The root vectors satisfy the orthogonal or symplectic adjoint identity. -/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix

variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}

include hx

theorem fit (i : Fin r) : i.val < size X r := by
  cases X <;> simp only [size] <;> omega

theorem rev_fit (i : Fin r) : mirror X r i.val < size X r ∧
    r ≤ mirror X r i.val ∧ mirror X r (mirror X r i.val) = i.val := by
  cases X <;> simp only [size,mirror] <;> first | contradiction | omega

theorem sk_top_top (i j : Fin r) : sk K X (unit K X r i.val j.val) =
    unit K X r i.val j.val - unit K X r (mirror X r j.val) (mirror X r i.val) := by
  rw [sk,adj_unit_nat K X _ _ (fit X hx i) (fit X hx j)]
  simp [eps,i.isLt,j.isLt,not_le.mpr]

theorem sk_top_bot (i j : Fin r) : sk K X (unit K X r i.val (mirror X r j.val)) =
    if X = .C then unit K X r i.val (mirror X r j.val) + unit K X r j.val (mirror X r i.val)
    else unit K X r i.val (mirror X r j.val) - unit K X r j.val (mirror X r i.val) := by
  rw [sk,adj_unit_nat K X _ _ (fit X hx i) (rev_fit X hx j).1]
  by_cases h : X = .C
  · subst X
    simp [eps,(rev_fit .C hx j).2.2,not_le.mpr i.isLt,(rev_fit .C hx j).2.1]
  · simp [eps,(rev_fit X hx j).2.2,h]

omit hx in
theorem sk_top_mid (i : Fin r) :
    sk K .B (unit K .B r i.val r) = vec K .B (.tip i) := by
  rw [sk,adj_unit_nat K .B _ _ (fit .B (by decide) i) (by simp [size]; omega)]
  have h : mirror .B r r = r := by simp only [mirror,size]; omega
  simp [h,eps,vec]

theorem diagonal_skew (i : Fin r) : Skew K X (Standard.diagonal K X r i) := by
  rw [Standard.diagonal,if_neg hx,← sk_top_top K X hx]
  exact sk_skew _ _ _

theorem vec_skew (t : Tag r) (ht : Valid X t) : Skew K X (vec K X t) := by
  cases t with
  | diff i j =>
    rw [vec,← sk_top_top K X hx]
    exact sk_skew _ _ _
  | plus i j =>
    rw [vec,← sk_top_bot K X hx]
    exact sk_skew _ _ _
  | tip i =>
    rcases ht with h|h
    · subst X
      rw [← sk_top_mid]
      exact sk_skew _ _ _
    subst X
    rw [Skew,vec,if_pos rfl,adj_unit_nat K .C _ _ (fit .C hx i) (rev_fit .C hx i).1]
    simp [eps,(rev_fit .C hx i).2.2,not_le.mpr i.isLt,(rev_fit .C hx i).2.1]

theorem simple_skew (hr : X.startsAt ≤ r) (i : Fin r) :
    Skew K X (positive K X r i) := by
  by_cases h : i.val+1 < r
  · let j : Fin r := ⟨i.val+1,h⟩
    have he : positive K X r i = vec K X (.diff i j) := by
      simp [positive,hx,show i.val + 1 ≠ r by omega,vec,j]
    rw [he]
    exact vec_skew K X hx _ (show i < j from Nat.lt_succ_self _)
  have he : i.val+1 = r := by omega
  cases X with
  | A => contradiction
  | B =>
    have e : positive K .B r i = vec K .B (.tip i) := by simp [positive,vec,he,show mirror .B r r = r by simp only [mirror,size];omega]
    rw [e]
    exact vec_skew K .B hx _ (Or.inl rfl)
  | C =>
    have e : positive K .C r i = vec K .C (.tip i) := by simp [positive,vec,he]
    rw [e]
    exact vec_skew K .C hx _ (Or.inr rfl)
  | D =>
    have hr' : 2 ≤ r := hr
    let j : Fin r := ⟨r-2,by omega⟩
    have e : positive K .D r i = vec K .D (.plus j i) := by simp [positive,vec,he,j]
    rw [e]
    exact vec_skew K .D hx _ (show j < i from Fin.lt_def.mpr (by simp [j]; omega))

theorem sea_skew (hr : X.startsAt ≤ r) (p : Pair r) (m : Sea K X p) : Skew K X m.val := by
  obtain ⟨m,hm⟩ := m
  change Skew K X m
  unfold algebra at hm
  induction hm using LieSubalgebra.lieSpan_induction with
  | mem x h =>
    rcases h with ((⟨i,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩)
    · exact diagonal_skew K X hx i
    · exact simple_skew K X hx hr i
    · exact skew_transpose K X _ (simple_skew K X hx hr i)
  | zero => rw [Skew,map_zero,neg_zero]
  | add _ _ _ _ ha hb => rw [Skew,map_add,ha,hb,neg_add,add_comm]
  | smul c _ _ ha => rw [Skew,map_smul,ha,smul_neg]
  | lie _ _ _ _ ha hb => exact skew_lie K X ha hb

end Seaweed.Standard.Fold
