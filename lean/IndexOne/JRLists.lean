import IndexOne.JRBase
import IndexOne.JRContract

/-!
# Last-joint factorization on lists

Before the shorter prefix runs out, reduction never reaches either suffix.
The difference of prefix sizes stays one. Thus the "overshoot" at the end
is exactly a singleton, which starts the normalized right row.
-/
namespace Seaweed.JR
open TypeC (accepts shrink)
open TypeD (reduce)

/-- No tail parameter means B/C, and a supplied deficit means D. -/
def test : Option ℕ → ℕ → List ℕ → List ℕ → Bool
  | none => accepts
  | some t => reduce t

theorem test_swap (t : Option ℕ) (n : ℕ) (xs ys : List ℕ) :
    test t n xs ys = test t n ys xs := by
  cases t
  · exact C_swap _ _ _
  · exact D_swap _ _ _ _

theorem test_eq (t : Option ℕ) (n x : ℕ) (xs ys : List ℕ) :
    test t (n+1) (x::xs) (x::ys) = false := by
  cases t <;> simp [test,accepts,reduce]

theorem test_lt (t : Option ℕ) (n : ℕ) {x y : ℕ} (h : x < y) (xs ys : List ℕ) :
    test t (n+1) (x::xs) (y::ys) = test t n xs (shrink x y ys) := by
  cases t <;> simp [test,accepts,reduce,h]

theorem test_gt (t : Option ℕ) (n : ℕ) {x y : ℕ} (h : y < x) (xs ys : List ℕ) :
    test t (n+1) (x::xs) (y::ys) = test t n (shrink y x xs) ys := by
  rw [test_swap, test_lt _ _ h, test_swap]

private def Pos (p : List ℕ) := ∀ i ∈ p, 0 < i

private theorem posCons (x : ℕ) (xs : List ℕ) : Pos (x::xs) ↔ 0 < x ∧ Pos xs :=
  List.forall_mem_cons

/-- Enough fuel for one row suffices, since each simultaneous head
reduction removes a positive length from that row. -/
theorem test_fuel (t : Option ℕ) (n m : ℕ) (a b : List ℕ)
    (ha : ∀ i ∈ a, 0 < i) (hb : ∀ i ∈ b, 0 < i)
    (hn : a.sum ≤ n) (hm : a.sum ≤ m) : test t n a b = test t m a b := by
  induction n generalizing m a b with
  | _ =>
    cases a with
    | nil => cases t <;> simp [test,accepts,reduce]
    | cons x xs =>
      rw [List.forall_mem_cons] at ha
      rw [List.sum_cons] at hn hm
      cases b with
      | nil => cases t <;> simp [test,accepts,reduce]
      | cons y ys =>
        rw [List.forall_mem_cons] at hb
        cases m with
        | zero => omega
        | succ m =>
          all_goals try omega
          all_goals rename_i n ih
          all_goals
            rcases lt_trichotomy x y with h | rfl | h
            · rw [test_lt _ _ h, test_lt _ _ h]
              exact ih _ _ _ ha.2 (shrink_pos h hb.2) (by omega) (by omega)
            · rw [test_eq,test_eq]
            · rw [test_gt _ _ h, test_gt _ _ h]
              exact ih _ _ _ (shrink_pos h ha.2) hb.2
                (by rw [shrink_sum h]; omega) (by rw [shrink_sum h]; omega)

private theorem one_list {b : List ℕ} (h : b.sum = 1) (hp : Pos b) : b = [1] := by
  cases b with
  | nil => simp at h
  | cons z zs =>
    rw [posCons] at hp
    rw [List.sum_cons] at h
    cases zs with
    | nil => simp at h; simp [h]
    | cons w ws =>
      rw [List.sum_cons] at h
      rw [posCons] at hp
      omega

private theorem cons_law (t : Option ℕ) (n m : ℕ) (a b u v : List ℕ)
    (ha : Pos a) (hb : Pos b) (hu : Pos u) (hv : Pos v)
    (hgap : a.sum + 1 = b.sum)
    (hn : a.sum + u.sum ≤ n) (hm : u.sum ≤ m) :
    test t n (a ++ u) (b ++ v) = true ↔ Conn a b ∧ test t m u (1::v) = true := by
  induction n generalizing a b with
  | _ =>
    cases a with
    | nil =>
      simp only [List.sum_nil,Nat.zero_add] at hn hgap
      have he : b = [1] := one_list hgap.symm hb
      subst b
      have hc : Conn [] [1] := by
        intro f _ _ i hi
        simp at hi
        rw [hi]
      simp only [List.nil_append, List.singleton_append, hc,true_and]
      rw [test_fuel t _ m _ _ hu (show Pos (1::v) from (posCons _ _).mpr ⟨by decide,hv⟩) hn hm]
    | cons x xs =>
      rw [posCons] at ha
      rw [List.sum_cons] at hn hgap
      cases b with
      | nil => simp at hgap
      | cons y ys =>
        all_goals try omega
        all_goals rename_i n ih
        all_goals
          rw [posCons] at hb
          rw [List.sum_cons] at hgap
          rw [List.cons_append, List.cons_append]
          rcases lt_trichotomy x y with h | rfl | h
          · rw [test_lt _ _ h, shrink_append, conn_shrink h]
            exact ih _ _ ha.2 (shrink_pos h hb.2)
              (by rw [shrink_sum h]; omega) (by omega)
          · rw [test_eq]
            have he := not_conn_eq ha.1 xs ys (by omega)
            simp [he]
          · rw [test_gt _ _ h, shrink_append, conn_swap, conn_shrink h, conn_swap]
            exact ih _ _ (shrink_pos h ha.2) hb.2
              (by rw [shrink_sum h]; omega) (by rw [shrink_sum h]; omega)

theorem split_lists (t : Option ℕ) (n m : ℕ) (a b u v : List ℕ)
    (ha : ∀ i ∈ a, 0 < i) (hb : ∀ i ∈ b, 0 < i)
    (hu : ∀ i ∈ u, 0 < i) (hv : ∀ i ∈ v, 0 < i)
    (hgap : a.sum + 1 = b.sum)
    (hn : a.sum + u.sum ≤ n) (hm : u.sum ≤ m) :
    test t n (a ++ u) (b ++ v) = true ↔ Conn a b ∧ test t m u (1::v) = true :=
  cons_law t n m a b u v ha hb hu hv hgap hn hm

end Seaweed.JR
