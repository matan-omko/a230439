import IndexOne.DCrossDouble
import IndexOne.JRBridge

/-!
# The two parity classes of doubled vertices

An odd-indexed vertex 2i+1 mirrors to 2σ(i). Hence the full row of
orthogonality conditions can be given by one equality per pair.
-/
namespace Seaweed.TypeD
open RootBits (blocks)
open Cascade (Valid incidence switched pad valid_iff_flat)
open JR (reverse_involutive reverse_le flat_blocks)

private def back : List Bool → List Bool
  | [] => []
  | b :: u => b :: false :: back u

private theorem double_eq (u : List Bool) :
    doubleBits u ++ [false] = false :: back u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [doubleBits,List.cons_append,List.cons_append,ih,back]

private theorem back_len (u : List Bool) : (back u).length = 2*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [back,ih]; omega

private theorem back_app (u v : List Bool) : back (u ++ v) = back u ++ back v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [back,ih]

private theorem back_rev (u : List Bool) :
    (back u).reverse ++ [false] = false :: back u.reverse := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [back, List.reverse_cons, List.reverse_cons, List.reverse_cons, back_app]
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc, ih]
    rfl

private theorem back_gaps (u : List Bool) : gaps (back u) = 2*gaps u := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [back,gaps,ih]; omega

private theorem gapsBound (u : List Bool) : gaps u ≤ u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [gaps]; omega

theorem reverse_odd (u : List Bool) {i : ℕ} (hi : i ≤ u.length) :
    reverseBlock (doubleBits u ++ [false]) (2*i+1) = 2 * reverseBlock u i := by
  have he : back u = back (u.take i) ++ back (u.drop i) := by
    rw [← back_app,List.take_append_drop]
  have hl : (back (u.take i)).length = 2*i := by simp [back_len, min_eq_left hi]
  have ht : (back u).take (2*i) = back (u.take i) := by
    rw [he,← hl,List.take_left]
  have hd : (back u).drop (2*i) = back (u.drop i) := by
    rw [he,← hl,List.drop_left]
  unfold reverseBlock
  rw [double_eq,List.take_succ_cons,List.drop_succ_cons,ht,hd,List.reverse_cons,
      back_rev,gaps,back_gaps,back_gaps]
  have h := gapsBound (u.take i).reverse
  rw [List.length_reverse,List.length_take] at h
  omega

theorem reverse_even (u : List Bool) {i : ℕ} (hi : i ≤ u.length) :
    reverseBlock (doubleBits u ++ [false]) (2*i) = 2 * reverseBlock u i + 1 := by
  have hj := reverse_le u hi
  have hh := reverse_odd u hj
  rw [reverse_involutive u hi] at hh
  have hl : 2*reverseBlock u i + 1 ≤ (doubleBits u ++ [false]).length := by
    rw [double_eq,List.length_cons,back_len]; omega
  simpa only [hh] using reverse_involutive _ hl

theorem flat_double (u : List Bool) (f : ℕ → ℚ) :
    Cascade.FlatOn (blocks (doubleBits u ++ [false,true])) f ↔
      ∀ i ≤ u.length, f (2*reverseBlock u i) = f (2*i+1) := by
  have he : doubleBits u ++ [false,true] = (doubleBits u ++ [false]) ++ [true] := by simp
  have hl : (doubleBits u ++ [false]).length = 2*u.length+1 := by
    rw [double_eq,List.length_cons,back_len]
  rw [he,flat_blocks,hl]
  constructor
  · intro h i hi
    rw [← reverse_odd u hi]
    exact h _ (by omega)
  · intro h j hj
    have hi : j/2 ≤ u.length := by omega
    by_cases hpar : j%2 = 0
    · have h' := h _ (reverse_le u hi)
      rw [reverse_involutive u hi] at h'
      conv => lhs; rw [show j = 2*(j/2) by omega, reverse_even u hi]
      exact h'.symm.trans (congrArg f (by omega))
    · conv => lhs; rw [show j = 2*(j/2)+1 by omega, reverse_odd u hi]
      exact (h _ hi).trans (congrArg f (by omega))

def flipLast (s : Bool) (m i : ℕ) (x : ℚ) := if s = true ∧ i = m then -x else x

theorem valid_double {n : ℕ} (u : List Bool) (hn : n = 2*u.length+2)
    (s : Bool) (w : Fin n → ℚ) :
    Cascade.Valid (incidence n (blocks (doubleBits u ++ [false,true])) 0 s) w ↔
      ∀ i ≤ u.length, pad w (2*reverseBlock u i) = flipLast s u.length i (pad w (2*i+1)) := by
  have hsum : (blocks (doubleBits u ++ [false,true])).sum = n := by
    have h := congrArg List.length (double_eq u)
    simp only [List.length_append,List.length_cons,List.length_nil,back_len] at h
    rw [full_sum]
    omega
  rw [valid_iff_flat (by simpa using hsum.le),flat_double]
  simp only [Nat.add_zero, and_iff_left (show ∀ i, (blocks (doubleBits u ++ [false,true])).sum ≤ i →
    i < (blocks (doubleBits u ++ [false,true])).sum → pad w i = 0 from fun _ h h' => (not_lt.mpr h h').elim)]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  have h : 2*reverseBlock u i + 1 ≠ n := by omega
  have e : 2*i+1+1 = n ↔ i = u.length := by omega
  simp [switched,flipLast,h,e]


private theorem flip_pair (a b : Bool) (m i : ℕ) (x : ℚ) :
    flipLast a m i (flipLast b m i x) = if a ≠ b ∧ i = m then -x else x := by
  cases a <;> cases b <;> by_cases h : i = m <;> simp [flipLast,h]

/-- Eliminate the odd coordinates. Only one edge can carry a sign change. -/
theorem trivial_iff_law {n : ℕ} (u : CutPair.Columns) (hn : n = 2*u.length+2)
    (a b : Bool) :
    (∀ w : Fin n → ℚ,
      Cascade.Valid (incidence n (blocks (doubleBits (u.map Prod.fst) ++ [false,true])) 0 a) w →
      Cascade.Valid (incidence n (blocks (doubleBits (u.map Prod.snd) ++ [false,true])) 0 b) w →
      w = 0) ↔
    (∀ f : ℕ → ℚ, (∀ i ≤ u.length, f (reverseBlock (u.map Prod.fst) i) =
      if a ≠ b ∧ i = u.length then -f (reverseBlock (u.map Prod.snd) i)
      else f (reverseBlock (u.map Prod.snd) i)) → ∀ i ≤ u.length, f i = 0) := by
  simp_rw [valid_double (n := n) (u.map Prod.fst) (by simpa only [List.length_map] using hn),
    valid_double (n := n) (u.map Prod.snd) (by simpa only [List.length_map] using hn),
    List.length_map]
  let A := reverseBlock (u.map Prod.fst)
  let B := reverseBlock (u.map Prod.snd)
  have hA (i : ℕ) (hi : i ≤ u.length) : A i ≤ u.length := by
    simpa [A] using reverse_le (u.map Prod.fst) (i := i) (by simpa using hi)
  have hB (i : ℕ) (hi : i ≤ u.length) : B i ≤ u.length := by
    simpa [B] using reverse_le (u.map Prod.snd) (i := i) (by simpa using hi)
  constructor
  · intro h f hf i hi
    let w : Fin n → ℚ := fun j =>
      if j.val % 2 = 0 then f (j.val/2)
      else flipLast b u.length (j.val/2) (f (B (j.val/2)))
    have he (j : ℕ) (hj : j ≤ u.length) : pad w (2*j) = f j := by
      rw [pad,dif_pos (show 2*j < n by omega)]
      simp [w]
    have ho (j : ℕ) (hj : j ≤ u.length) :
        pad w (2*j+1) = flipLast b u.length j (f (B j)) := by
      rw [pad,dif_pos (show 2*j+1 < n by omega)]
      simp [w,show (2*j+1)/2 = j by omega, show (2*j+1)%2 = 1 by omega]
    have hz : w = 0 := by
      apply h
      · intro j hj
        rw [he _ (hA j hj), ho _ hj, flip_pair]
        exact hf j hj
      · intro j hj
        rw [he _ (hB j hj), ho _ hj, flip_pair]
        simp [B]
    rw [← he i hi,hz]
    simp [pad]
  · intro h w ha hb
    have he (j : ℕ) (hj : j ≤ u.length) : pad w (2*j) = 0 := by
      refine h (fun k => pad w (2*k)) ?_ j hj
      intro i hi
      dsimp only
      rw [ha i hi,hb i hi,← flip_pair]
      simp [flip_pair]
    have ho (j : ℕ) (hj : j ≤ u.length) : pad w (2*j+1) = 0 := by
      have hz := hb j hj
      rw [he _ (hB j hj)] at hz
      unfold flipLast at hz
      split at hz <;> simpa using hz.symm
    funext j
    change w j = 0
    rw [← Cascade.pad_fin w j]
    have ht : j.val/2 ≤ u.length := by omega
    by_cases hp : j.val%2 = 0
    · have hs := he _ ht
      rwa [show 2*(j.val/2) = j.val by omega] at hs
    · have hs := ho _ ht
      rwa [show 2*(j.val/2)+1 = j.val by omega] at hs

end Seaweed.TypeD
