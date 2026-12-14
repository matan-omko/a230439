import IndexOne.Words

/-! # Finite, independently checkable connectivity witnesses
The list of iterates of the product of the block reversals gives a sufficient
certificate of connectivity. Only soundness is needed for lower bounds. -/
namespace Seaweed

theorem run_le (r : Bool) (w : Word) : run r w ≤ w.length := by
  induction w with
  | nil => simp [run]
  | cons a w ih => simp only [run, List.length_cons]; split <;> omega

theorem revAt_le (r : Bool) (w : Word) {i : Nat} (hi : i ≤ w.length) :
    revAt r w i ≤ w.length := by
  have h := run_le r (w.drop i)
  rw [List.length_drop] at h
  unfold revAt
  omega

def orbitList (w : Word) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, i => i :: orbitList w k (revAt true w (revAt false w i))

def check (w : Word) : Bool :=
  let visited := orbitList w (w.length + 1) 0
  (List.range (w.length + 1)).all fun x => visited.contains x

theorem orbitList_const {w : Word} {f : Nat → Bool}
    (h : ∀ r i, i ≤ w.length → f (revAt r w i) = f i)
    {k i j : Nat} (hi : i ≤ w.length) (hj : j ∈ orbitList w k i) : f j = f i := by
  induction k generalizing i with
  | zero => simp [orbitList] at hj
  | succ k ih =>
    rw [orbitList, List.mem_cons] at hj
    rcases hj with rfl | hj
    · rfl
    · have h₁ := revAt_le false w hi
      exact (ih (revAt_le true w h₁) hj).trans ((h true _ h₁).trans (h false _ hi))

theorem check_sound {w : Word} (hw : check w = true) : Connected w := by
  intro f hf i hi
  unfold check at hw
  have h := List.all_eq_true.mp hw i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact orbitList_const hf (Nat.zero_le _) (List.contains_iff_mem.mp h)

end Seaweed
