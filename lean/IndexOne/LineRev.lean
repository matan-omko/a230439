import IndexOne.LineBase

/-!
# Reflection inside a linked interval

A cut traps every vertex weakly to its left. Across an uncut gap the left
run grows by one and the right run shrinks by one, so the sum of a vertex
and its reflection stays constant.
-/
namespace Seaweed.Standard.Line
variable {r : ℕ}

private theorem forward (a : Row r) (i : V r) : Link a i (rev a i) := by
  intro k hik hki
  by_contra! h
  have hk : k.val < (List.ofFn a).length := by simp
  have he := List.take_append_drop k.val (List.ofFn a)
  rw [List.drop_eq_getElem_cons hk, List.getElem_ofFn,
    show a ⟨k.val, by omega⟩ = true by simpa using h] at he
  have hl := List.length_take_of_le hk.le
  have ht := CutPair.trapped ((List.ofFn a).take k.val) ((List.ofFn a).drop (k.val+1))
    (i := i.val) (hl.symm ▸ hik)
  rw [he, hl] at ht
  exact (Nat.not_lt_of_le ht) hki

theorem rev_link (a : Row r) (i : V r) : Link a i (rev a i) ∧ Link a (rev a i) i := by
  have h : rev a (rev a i) = i := MaskBridge.row_involutive (n := r+1) a i
  exact ⟨forward a i, by simpa only [h] using forward a (rev a i)⟩

private theorem step (w : List Bool) (k : ℕ) (hk : k < w.length) (h : w[k] = false) :
    k + reverseBlock w k = (k+1) + reverseBlock w (k+1) := by
  unfold reverseBlock
  rw [List.take_succ_eq_append_getElem hk, List.drop_eq_getElem_cons hk, h,
    List.reverse_append, List.reverse_singleton, List.singleton_append, gaps, gaps]
  omega

private theorem sum_le (a : Row r) (i j : V r) (h : Link a i j) (hl : i.val ≤ j.val) :
    i.val + (rev a i).val = j.val + (rev a j).val := by
  suffices ∀ k, i.val ≤ k → k ≤ j.val →
      i.val + (rev a i).val = k + reverseBlock (List.ofFn a) k from this j.val hl le_rfl
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ k hk ih =>
    intro hj
    have hkr : k < r := by omega
    refine (ih (by omega)).trans (step _ k (by simpa using hkr) ?_)
    rw [List.getElem_ofFn]
    exact h ⟨k,hkr⟩ hk hj

theorem rev_sum (a : Row r) (i j : V r) (h : Link a i j) (h' : Link a j i) :
    i.val + (rev a i).val = j.val + (rev a j).val := by
  rcases le_total i.val j.val with hl | hl
  · exact sum_le a i j h hl
  · exact (sum_le a j i h' hl).symm

end Seaweed.Standard.Line
