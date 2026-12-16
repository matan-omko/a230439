import IndexOne.PinDefs
import IndexOne.Exposure
import IndexOne.JRLists
import IndexOne.JRWords

/-!
# Reduction and the two pinned-forest tests

For positive block lengths, simultaneous head contraction removes as many
edges as vertices, preserving the pin locations relative to the short
endpoint. Zero on the pins forces zero everywhere exactly when the same
holds after contraction. Equal heads trap an unpinned component. With one
empty row, the only possibilities are a row of singletons or, for the odd
D tail, singletons followed by one block of size two or three.
-/

namespace Seaweed.Cert
open JR
open TypeC (accepts shrink)
open TypeD (reduce tailOK)

variable {x y t p : ℕ} {xs ys : List ℕ}

theorem edges_cons (x : ℕ) (xs : List ℕ) :
    edges (x :: xs) = x / 2 + edges xs := by simp [edges]

theorem edges_append (xs ys : List ℕ) :
    edges (xs ++ ys) = edges xs + edges ys := by simp [edges]

theorem edges_odds (xs : List ℕ) : 2 * edges xs + odds xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [edges_cons,List.sum_cons]
    have h : odds (x :: xs) = x%2 + odds xs := by simp [odds]
    omega

private theorem edges_shrink (h : x < y) (ys : List ℕ) :
    x / 2 + y / 2 + edges ys = x + edges (shrink x y ys) := by
  have h₀ := edges_odds ys
  have h₁ := edges_odds (shrink x y ys)
  rw [JR.shrink_sum h, shrink_odds h] at h₁
  omega

theorem forest_swap (xs ys : List ℕ) (p : ℕ) :
    Forest xs ys p ↔ Forest ys xs p := by
  unfold Forest Anchored
  rw [max_comm xs.sum ys.sum,min_comm xs.sum ys.sum,add_comm (edges xs) (edges ys)]
  apply and_congr_left
  intro _
  constructor <;> intro h f hx hy <;> exact h f hy hx

theorem anchored_shrink (h : x < y) (xs ys : List ℕ) (p : ℕ) :
    Anchored (x :: xs) (y :: ys) p ↔ Anchored xs (shrink x y ys) p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
  have hk : 0 < k := by omega
  have hsum : max (x::xs).sum ((x+k)::ys).sum =
      x + max xs.sum (shrink x (x+k) ys).sum := by
    rw [JR.shrink_sum h, List.sum_cons, List.sum_cons]
    omega
  have hmin : min (x::xs).sum ((x+k)::ys).sum =
      x + min xs.sum (shrink x (x+k) ys).sum := by
    rw [JR.shrink_sum h, List.sum_cons, List.sum_cons]
    omega
  unfold Anchored
  rw [hsum,hmin]
  constructor
  · intro hc g h₁ h₂ hz i hi
    let f (j : ℕ) := if j < x then g (rot x k j) else g (j-x)
    have ht (j : ℕ) : f (x+j) = g j := by simp [f]
    have ht' : (fun j => f (x+j)) = g := funext ht
    have he : Flat (x :: xs) f ∧ Flat ((x+k) :: ys) f := by
      rw [both_flat hk, ht']
      refine ⟨?_,h₁,h₂⟩
      intro j hj
      rw [ht]
      unfold f
      split
      · rfl
      · have hr : rot x k j = j-x := by
          conv => lhs; rw [show j=x+(j-x) by omega]
          exact rot_tail (by omega)
        rw [hr]
    rw [← ht i]
    refine hc _ he.1 he.2 ?_ _ (by omega)
    intro j hj hj'
    rw [show j = x+(j-x) by omega, ht]
    exact hz _ (by omega) (by omega)
  · intro hc f h₁ h₂ hz i hi
    obtain ⟨hp,hx,hy⟩ := (both_flat hk xs ys).mp ⟨h₁,h₂⟩
    have H := hc _ hx hy (fun j _ _ => hz (x+j) (by omega) (by omega))
    by_cases e : i < x
    · rw [hp i (by omega)]
      have hb : k ≤ max xs.sum (shrink x (x+k) ys).sum := by
        rw [JR.shrink_sum h]
        omega
      exact H (rot x k i) ((Nat.mod_lt _ hk).trans_le hb)
    · conv => lhs; rw [show i=x+(i-x) by omega]
      exact H (i-x) (by omega)

theorem forest_shrink (h : x < y) (xs ys : List ℕ) (p : ℕ) :
    Forest (x :: xs) (y :: ys) p ↔ Forest xs (shrink x y ys) p := by
  unfold Forest
  rw [anchored_shrink h, edges_cons, edges_cons, List.sum_cons, List.sum_cons,
    JR.shrink_sum h]
  have := edges_shrink h ys
  exact and_congr_right fun _ => by omega

theorem not_forest_eq (hx : 0 < x) (xs ys : List ℕ) (p : ℕ) :
    ¬ Forest (x::xs) (x::ys) p := by
  let g (i : ℕ) := decide (i < x)
  have H (s : List ℕ) : Flat (x :: s) g := by
    rw [Flat]
    constructor
    · intro i hi
      simp [g,hi,show x-1-i<x by omega]
    · exact flat_const s (fun i => by simp [g])
  intro hc
  have he := hc.1 g (H xs) (H ys)
  simp only [List.sum_cons] at he
  have hr := he (fun i hi _ => by simp [g,show ¬i<x by omega]) 0 (by omega)
  simp [g,hx] at hr

private theorem flat_vanish {f : ℕ → Bool} (xs : List ℕ) (h : ∀ i < xs.sum, f i = false) :
    Flat xs f := by
  induction xs generalizing f with
  | nil => trivial
  | cons x xs ih =>
    rw [List.sum_cons] at h
    rw [Flat]
    exact ⟨fun i _ => (h _ (by omega)).trans (h _ (by omega)).symm,
      ih (fun i _ => h _ (by omega))⟩

private theorem edges_zero (hx : ∀ i ∈ xs, 0 < i) :
    edges xs = 0 ↔ ∀ i ∈ xs, i = 1 := by
  induction xs with
  | nil => simp [edges]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    rw [edges_cons, List.forall_mem_cons, Nat.add_eq_zero_iff, ih hx.2]
    have := hx.1
    exact and_congr_left fun _ => by omega

theorem forest_pinned (hy : ∀ i ∈ ys, 0 < i) :
    Forest [] ys ys.sum ↔ ∀ i ∈ ys, i = 1 := by
  have ha : Anchored [] ys ys.sum := by
    intro f _ _ h i hi
    exact h i (by simp) (by simpa using hi)
  unfold Forest
  rw [← edges_zero hy]
  simp only [ha, true_and]
  simp [edges]

private theorem anchor_last {a : ℕ} (ha : 0 < a) (v : List ℕ) :
    Anchored [] (v ++ [a]) ((v ++ [a]).sum-1) ↔ 2 ≤ a := by
  unfold Anchored
  simp only [List.sum_nil, List.sum_append, List.sum_cons, Nat.add_zero, zero_min, Nat.max_eq_right (Nat.zero_le _),
    Nat.zero_add]
  constructor
  · intro hc
    by_cases hl : 2 ≤ a
    · exact hl
    have he : a = 1 := by omega
    subst a
    let f (i : ℕ) := decide (i = v.sum)
    have hf : Flat (v ++ [1]) f := by
      rw [flat_cat]
      exact ⟨flat_vanish v (fun i hi => by simp [f,hi.ne]),
        ⟨fun i hi => by rw [show i = 0 by omega],trivial⟩⟩
    have hj := hc f trivial hf (fun i _ hi => by simp [f,show i ≠ v.sum by omega]) v.sum (by omega)
    simp [f] at hj
  · intro h f _ hf hz i hi
    have he := (flat_cat v [a] f).mp hf
    by_cases h' : i < v.sum+a-1
    · exact hz i (Nat.zero_le _) h'
    have ha' : Pal a (fun j => f (v.sum+j)) := he.2.1
    have h₁ : f (v.sum+(a-1)) = f v.sum := by simpa using ha' 0 ha
    rw [show i = v.sum+(a-1) by omega,h₁]
    exact hz _ (by omega) (by omega)

theorem forest_last (hy : ∀ i ∈ ys, 0 < i) (h : 0 < ys.sum) :
    Forest [] ys (ys.sum-1) ↔
      (match ys.reverse with
      | [] => false
      | x :: v => (x == 2 || x == 3) && v.all (· == 1)) = true := by
  cases ys using List.reverseRecOn with
  | nil => simp at h
  | append_singleton v x =>
    have hv : (∀ i ∈ v, 0 < i) ∧ 0 < x :=
      ⟨fun i hi => hy i (by simp [hi]),hy x (by simp)⟩
    unfold Forest
    rw [anchor_last hv.2,edges_append]
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_reverse,
      ← edges_zero hv.1, List.sum_nil, Nat.max_eq_right (Nat.zero_le _)]
    rw [show edges [] = 0 from rfl, show edges [x] = x/2 by simp [edges]]
    omega

/-- The reduction proof is uniform in the boundary test. -/
private theorem reduction_forest (T : Option ℕ) (p d : ℕ)
    (base : ∀ (k : ℕ) (zs : List ℕ), (∀ i ∈ zs, 0 < i) → d = zs.sum →
      (test T k [] zs = true ↔ Forest [] zs p))
    {n : ℕ} {xs ys : List ℕ} (hx : ∀ i ∈ xs, 0 < i) (hy : ∀ i ∈ ys, 0 < i)
    (hl : max xs.sum ys.sum ≤ n) (hd : d = gap xs.sum ys.sum) :
    test T n xs ys = true ↔ Forest xs ys p := by
  induction n generalizing xs ys with
  | _ =>
    cases xs with
    | nil => exact base _ ys hy (by simpa [gap] using hd)
    | cons x xs =>
      cases ys with
      | nil =>
        rw [test_swap,forest_swap]
        exact base _ _ hx (by simpa [gap] using hd)
      | cons y ys =>
        rw [List.forall_mem_cons] at hx hy
        rw [List.sum_cons, List.sum_cons] at hl hd
        all_goals try omega
        all_goals rename_i n ih
        all_goals
          rcases lt_trichotomy x y with h | rfl | h
          · rw [test_lt _ _ h, forest_shrink h]
            exact ih hx.2 (shrink_pos h hy.2) (by rw [JR.shrink_sum h]; omega)
              (by rw [JR.shrink_sum h]; unfold gap at *; omega)
          · rw [test_eq]
            simp [not_forest_eq hx.1 xs ys p]
          · rw [test_gt _ _ h, forest_swap, forest_shrink h, forest_swap]
            exact ih (shrink_pos h hx.2) hy.2 (by rw [JR.shrink_sum h]; omega)
              (by rw [JR.shrink_sum h]; unfold gap at *; omega)

/-- The B/C reduction detects exactly the invariant-colouring forest test
with the entire tail pinned. -/
theorem c_forest {n : ℕ} {xs ys : List ℕ}
    (hx : ∀ i ∈ xs, 0 < i) (hy : ∀ i ∈ ys, 0 < i)
    (hl : max xs.sum ys.sum ≤ n) (hd : 0 < gap xs.sum ys.sum) :
    accepts n xs ys = true ↔ Forest xs ys (gap xs.sum ys.sum) := by
  refine reduction_forest none _ _ ?_ hx hy hl (rfl : gap xs.sum ys.sum = _)
  intro k zs hpos he
  have hn : zs ≠ [] := by rintro rfl; simp [he] at hd
  rw [he, forest_pinned hpos]
  simp [test,accepts,hn,List.all_eq_true]

/-- The D reduction detects exactly the invariant-colouring forest test
with the last site unpinned precisely for odd deficit. -/
theorem d_forest {n t : ℕ} {xs ys : List ℕ}
    (hx : ∀ i ∈ xs, 0 < i) (hy : ∀ i ∈ ys, 0 < i)
    (hl : max xs.sum ys.sum ≤ n) (ht : t = gap xs.sum ys.sum) (hd : 2 ≤ t) :
    reduce t n xs ys = true ↔ Forest xs ys (t - t%2) := by
  refine reduction_forest (some t) _ t ?_ hx hy hl ht
  intro k zs hpos he
  simp only [test,reduce,tailOK,beq_iff_eq]
  split
  · rename_i h
    rw [h,Nat.sub_zero,he,forest_pinned hpos]
    simp [List.all_eq_true]
  · rename_i h
    rw [show t % 2 = 1 by omega, he, forest_last hpos (by omega)]
    cases zs.reverse <;> rfl

end Seaweed.Cert
