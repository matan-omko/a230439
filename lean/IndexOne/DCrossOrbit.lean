import IndexOne.DCross
import IndexOne.JRBridge
import IndexOne.MaskBridge

/-!
# A single sign reversal along a cyclic orbit

If the two signs agree the constant coloring survives. If there is a
second orbit the mask of a component avoiding the changed edge survives.
For a transitive pair, start at the upper image of the last vertex.
Every step preserves the value of that image, even a step returning to
it. The changed edge then forces this common value to equal its negative.
-/
namespace Seaweed.TypeD
open CutPair (Trans Columns)
open Function

theorem sign_orbit (u : Columns) (a b : Bool) :
    (∀ f : ℕ → ℚ, (∀ i ≤ u.length, f (reverseBlock (u.map Prod.fst) i) =
      if a ≠ b ∧ i = u.length then -f (reverseBlock (u.map Prod.snd) i)
      else f (reverseBlock (u.map Prod.snd) i)) →
      ∀ i ≤ u.length, f i = 0) ↔ a ≠ b ∧ Trans u := by
  let n := u.length
  let x := reverseBlock (u.map Prod.fst)
  let y := reverseBlock (u.map Prod.snd)
  have hx (i) (hi : i ≤ n) : x i ≤ n := by
    simpa [x,n] using JR.reverse_le (u.map Prod.fst) (i := i) (by simpa using hi)
  have hy (i) (hi : i ≤ n) : y i ≤ n := by
    simpa [y,n] using JR.reverse_le (u.map Prod.snd) (i := i) (by simpa using hi)
  change (∀ f : ℕ → ℚ, (∀ i ≤ n, f (x i) =
    if a ≠ b ∧ i = n then -f (y i) else f (y i)) → ∀ i ≤ n, f i = 0) ↔ _
  constructor
  · intro h
    have hab : a ≠ b := by
      intro e
      have := h (fun _ => 1) (fun _ _ => by simp [e]) 0 (Nat.zero_le _)
      exact one_ne_zero this
    refine ⟨hab, ?_⟩
    let p : TypeB.Pair n := (CutPair.columns n).symm ⟨u,rfl⟩
    have hp : (CutPair.columns n p).val = u := by simp [p]
    rw [← hp, ← CutPair.index_iff, MaskBridge.criterion]
    intro m hm he
    obtain ⟨⟨i,hi⟩,hz⟩ := (Finset.mem_filter.mp hm).2
    obtain ⟨hp₁,hp₂⟩ := RootBits.rows n p
    rw [hp] at hp₁ hp₂
    let g := fun j => if hj : j ≤ n then m ⟨j,by omega⟩ else false
    have ge (j : Fin (n+1)) : g j.val = m j := dif_pos (by omega : j.val ≤ n)
    have gi (j) (hj : j ≤ n) : g (x j) = g (y j) := by
      let k : Fin (n+1) := ⟨j, by omega⟩
      have hmk : m (MaskBridge.row p.1 k) = m (MaskBridge.row p.2 k) := congrFun he k
      rw [← ge,← ge] at hmk
      simpa only [MaskBridge.row,← hp₁,← hp₂,k] using hmk
    let f : ℕ → ℚ := fun j => if g j = g (y n) then 0 else 1
    have hf := h f (by
      intro j hj
      unfold f
      rw [gi j hj]
      by_cases e : j = n <;> simp [e])
    have all (j : Fin (n+1)) : m j = g (y n) := by
      simpa [f, ge] using hf j.val (by omega)
    have hzi := (all i).trans (all ⟨0,by omega⟩).symm
    rw [hi,hz _ rfl] at hzi
    contradiction
  · rintro ⟨hab,ht⟩ f hf
    have step (j) (hj : j ≤ n) (h : f j = f (x n)) : f (x (y j)) = f (x n) := by
      by_cases e : y j = n
      · rw [e]
      have hyy : y (y j) = j :=
        JR.reverse_involutive (u.map Prod.snd) (i := j) (by simpa using hj)
      rw [hf _ (hy _ hj),if_neg (by simp [e]),hyy,h]
    have all (j) (hj : j ≤ n) : f j = f (x n) := by
      obtain ⟨k,hk⟩ := ht (x n) j (hx n le_rfl) hj
      have h (l : ℕ) : (x ∘ y)^[l] (x n) ≤ n ∧ f ((x ∘ y)^[l] (x n)) = f (x n) := by
        induction l with
        | zero => exact ⟨hx n le_rfl,rfl⟩
        | succ l ih =>
          rw [iterate_succ_apply']
          exact ⟨hx _ (hy _ ih.1),step _ ih.1 ih.2⟩
      exact hk ▸ (h k).2
    have hlast := hf n le_rfl
    rw [if_pos ⟨hab,rfl⟩,all _ (hy n le_rfl)] at hlast
    intro j hj
    rw [all j hj]
    rw [eq_neg_iff_add_eq_zero, ← two_mul] at hlast
    exact (mul_eq_zero.mp hlast).resolve_left (by decide)

end Seaweed.TypeD
