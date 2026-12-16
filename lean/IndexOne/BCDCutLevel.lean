import IndexOne.BCDBase

/-!
# Integral levels for the two block projections

The level of a vertex in the first half is twice the number of omitted
chain nodes to its right, with an endpoint correction at the D fork.
The reflected vertex has the opposite level. A positive root belongs to
the row precisely when its two matrix indices have equal levels.
-/
namespace Seaweed.Standard.Fold
open Family

variable {r : ℕ}

def cuts (a : Row r) (i j : ℕ) : ℤ :=
  (Finset.univ.filter fun k : Fin r => i ≤ k.val ∧ k.val < j ∧ a k = true).card

theorem cuts_nonneg (a : Row r) (i j : ℕ) : 0 ≤ cuts a i j := by
  unfold cuts
  exact Int.natCast_nonneg _

theorem cuts_zero (a : Row r) (i j : ℕ) : cuts a i j = 0 ↔ path a i j := by
  simp only [cuts, Nat.cast_eq_zero,Finset.card_eq_zero,Finset.eq_empty_iff_forall_not_mem,
    Finset.mem_filter,Finset.mem_univ,true_and,not_and, Bool.not_eq_true,path]

theorem cuts_self (a : Row r) (i : ℕ) : cuts a i i = 0 :=
  (cuts_zero a i i).mpr (by intro k h g; omega)

theorem cuts_split (a : Row r) {i j k : ℕ} (hi : i ≤ j) (hj : j ≤ k) :
    cuts a i k = cuts a i j + cuts a j k := by
  let T (u v : ℕ) := Finset.univ.filter fun t : Fin r =>
    u ≤ t.val ∧ t.val < v ∧ a t = true
  have e : T i k = T i j ∪ T j k := by
    ext t
    simp only [T,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    cases a t <;> simp
    omega
  have d : Disjoint (T i j) (T j k) := by
    rw [Finset.disjoint_left]
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
    rintro t ⟨_,h,_⟩ ⟨g,_⟩
    omega
  change ((T i k).card : ℤ) = ((T i j).card : ℤ) + ((T j k).card : ℤ)
  rw [e,Finset.card_union_of_disjoint d,Nat.cast_add]

def level (X : Family) (a : Row r) (i : ℕ) : ℤ :=
  if X = .D then 2 * cuts a i (r-1) + cuts a (r-1) r - cuts a (r-2) (r-1)
  else 2 * cuts a i r

def lv (X : Family) (a : Row r) (i : ℕ) : ℤ :=
  if i < r then level X a i else if X = .B ∧ i = r then 0 else -level X a (mirror X r i)

theorem lv_first (X : Family) (a : Row r) {i : ℕ} (hi : i < r) :
    lv X a i = level X a i := if_pos hi

theorem lv_mirror (X : Family) (hx : X ≠ .A) (a : Row r) {i : ℕ} (hi : i < r) :
    lv X a (mirror X r i) = -lv X a i := by
  have h : ¬mirror X r i < r := by cases X <;> simp [mirror,size] at * <;> omega
  have hb : ¬(X = .B ∧ mirror X r i = r) := by
    rintro ⟨rfl,e⟩
    simp [mirror,size] at e
    omega
  have h2 : mirror X r (mirror X r i) = i := by cases X <;> simp [mirror,size] <;> omega
  rw [lv_first X a hi,lv,if_neg h,if_neg hb,h2]

theorem lv_middle (a : Row r) : lv .B a r = 0 := by simp [lv]

theorem lv_diff (X : Family) (a : Row r) (i j : Fin r) (h : i ≤ j) :
    lv X a i.val = lv X a j.val + 2 * cuts a i.val j.val := by
  rw [lv_first X a i.isLt,lv_first X a j.isLt]
  have l : i.val ≤ j.val := h
  unfold level
  split
  · rw [cuts_split a l (show j.val ≤ r-1 by omega)]
    ring
  · rw [cuts_split a l (show j.val ≤ r by omega)]
    ring

theorem lv_plus_D (a : Row r) (i j : Fin r) (h : i < j) :
    0 ≤ lv .D a i.val + lv .D a j.val ∧
      (lv .D a i.val + lv .D a j.val = 0 ↔
        path a i (r-2) ∧ path a (r-1) r ∧ (j.val + 1 = r ∨ path a (r-2) (r-1))) := by
  have hi : i.val < j.val := h
  rw [lv_first .D a i.isLt,lv_first .D a j.isLt]
  simp only [level,if_true,← cuts_zero]
  have hl := cuts_nonneg a (r-1) r
  have hm := cuts_nonneg a (r-2) (r-1)
  have hn := cuts_nonneg a i.val (r-2)
  have hi' := cuts_split a (show i.val ≤ r-2 by omega) (show r-2 ≤ r-1 by omega)
  by_cases hj : j.val + 1 = r
  · have he : cuts a j.val (r-1) = 0 := by
      rw [show j.val = r-1 by omega,cuts_self]
    omega
  have hj' := cuts_split a (show j.val ≤ r-2 by omega) (show r-2 ≤ r-1 by omega)
  have hj'' := cuts_split a hi.le (show j.val ≤ r-2 by omega)
  have hm' := cuts_nonneg a j.val (r-2)
  have ht := cuts_nonneg a i.val j.val
  omega

theorem pivot_level (X : Family) (hx : X ≠ .A) {r : ℕ}
    (hr : X.startsAt ≤ r) (a : Row r) (t : Tag r) (ht : Valid X t) :
    let i := (pivot X t).1
    let j := (pivot X t).2
    lv X a j ≤ lv X a i ∧ (lv X a i = lv X a j ↔ On X a t) := by
  cases t with
  | diff i j =>
    change i < j at ht
    simp only [pivot,On,← cuts_zero]
    have h := lv_diff X a i j ht.le
    have hh := cuts_nonneg a i j
    omega
  | plus i j =>
    change i < j at ht
    simp only [pivot,On,lv_mirror X hx a j.isLt]
    split
    · rename_i he
      subst X
      have h := lv_plus_D a i j ht
      rw [← h.2]
      omega
    · rename_i hn
      rw [lv_first X a i.isLt,lv_first X a j.isLt,level,level,if_neg hn,if_neg hn,← cuts_zero]
      have hs := cuts_split a (show i.val ≤ j.val from ht.le) j.isLt.le
      have h₁ := cuts_nonneg a i j
      have h₂ := cuts_nonneg a j r
      omega
  | tip i =>
    have h := cuts_nonneg a i r
    rcases (show X = .B ∨ X = .C from ht) with rfl|rfl
    · simp only [pivot,reduceCtorEq,if_false,lv_middle,lv_first .B a i.isLt,level,On,← cuts_zero]
      omega
    · simp only [pivot,if_true,lv_mirror .C hx a i.isLt,lv_first .C a i.isLt,level,
        reduceCtorEq,if_false,On,← cuts_zero]
      omega

end Seaweed.Standard.Fold
