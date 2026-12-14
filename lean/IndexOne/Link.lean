import IndexOne.Transitive
import IndexOne.Flip
import IndexOne.Orbit

namespace Seaweed

private theorem iter_val (w : Word) (i : Fin (w.length + 1)) (k : ℕ) :
    ((flipAt w true ∘ flipAt w false)^[k] i).val =
      (revAt true w ∘ revAt false w)^[k] i.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change revAt true w (revAt false w ((flipAt w true ∘ flipAt w false)^[k] i).val) = _
    rw [ih]
    rfl

private theorem word_orbit (w : Word) :
    TransitiveWord w ↔
    ∀ i j : Fin (w.length + 1), ∃ k : ℕ, (flipAt w true ∘ flipAt w false)^[k] i = j := by
  constructor
  · intro h i j
    obtain ⟨k, hk⟩ := h i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    exact ⟨k, Fin.ext ((iter_val w i k).trans hk)⟩
  · intro h i j hi hj
    obtain ⟨k, hk⟩ := h ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩
    exact ⟨k, (iter_val w _ k).symm.trans (congrArg Fin.val hk)⟩

private theorem word_connected (w : Word) :
    Connected w ↔
    ∀ f : Fin (w.length + 1) → Bool,
       (∀ i, f (flipAt w true i) = f i) →
       (∀ i, f (flipAt w false i) = f i) → ∀ i j, f i = f j := by
  constructor
  · intro hc f ht hb i j
    let g (x : ℕ) := if h : x ≤ w.length then f ⟨x, Nat.lt_succ_of_le h⟩ else false
    have hgf (x : Fin (w.length+1)) : g x.val = f x := by
      simp [g, Nat.le_of_lt_succ x.isLt]
    have hinv : ∀ b x, x ≤ w.length → g (revAt b w x) = g x := by
      intro b x hx
      let y : Fin (w.length+1) := ⟨x, Nat.lt_succ_of_le hx⟩
      change g (flipAt w b y).val = g y.val
      rw [hgf, hgf]
      cases b
      · exact hb y
      · exact ht y
    rw [← hgf i, ← hgf j]
    exact (hc g hinv _ (Nat.le_of_lt_succ i.isLt)).trans
      (hc g hinv _ (Nat.le_of_lt_succ j.isLt)).symm
  · intro h f hf i hi
    exact h (fun j => f j.val) (fun j => hf true _ (Nat.le_of_lt_succ j.isLt))
      (fun j => hf false _ (Nat.le_of_lt_succ j.isLt))
      ⟨i, Nat.lt_succ_of_le hi⟩ ⟨0, Nat.succ_pos _⟩

/-- The single-orbit and path formulations agree, including the empty word. -/
theorem transitive_iff_path (w : Word) : TransitiveWord w ↔ Path w := by
  rw [word_orbit, orbit_iff _ _ (flip_involutive w true) (flip_involutive w false),
      flip_card, flip_card, Path, word_connected, Total]

end Seaweed
