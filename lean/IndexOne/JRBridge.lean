import IndexOne.CascadeIncidence
import IndexOne.RootBits
import IndexOne.JRWords

/-! Column constraints and arithmetically defined reversals. -/
namespace Seaweed.JR
open Cascade RootBits

theorem reverse_bit (xs : List Bool) : reverseBlock xs = revAt true (bitWord xs) := by
  have hv : ((bitWord xs).map CutPair.encode).map Prod.fst = xs := by
    unfold bitWord
    rw [List.map_map, List.map_map]
    exact (List.map_congr_left (g := id) (by intro b _; cases b <;> rfl)).trans (List.map_id xs)
  simpa only [if_true, hv] using CutPair.reversal true (bitWord xs)

theorem reverse_le (xs : List Bool) {i : ℕ} (hi : i ≤ xs.length) :
    reverseBlock xs i ≤ xs.length := by
  rw [reverse_bit]
  simpa [bitWord] using revAt_le true (bitWord xs) (i := i) (by simpa [bitWord] using hi)

theorem reverse_involutive (xs : List Bool) {i : ℕ} (hi : i ≤ xs.length) :
    reverseBlock xs (reverseBlock xs i) = i := by
  rw [reverse_bit]
  exact revAt_involutive _ _ _ (by simpa [bitWord] using hi)

theorem blocks_complete (xs : List Bool) :
    blocks (xs ++ [true]) = complete true (bitWord xs) := by
  simp [blocks,bitWord,complete]

theorem blocks_sum (xs : List Bool) : (blocks (xs ++ [true])).sum = xs.length+1 := by
  rw [blocks_complete,complete_sum]
  simp [bitWord]

theorem flat_tests {α : Type} (xs : List ℕ) (f : ℕ → α) :
    FlatOn xs f ↔ ∀ p : α → Bool, Flat xs (p ∘ f) := by
  classical
  induction xs generalizing f with
  | nil => simp [FlatOn,Flat]
  | cons n xs ih =>
    simp only [FlatOn,Flat,ih,PalOn,Pal,Function.comp_apply]
    constructor
    · exact fun ⟨h₁,h₂⟩ p => ⟨fun i hi => congrArg p (h₁ i hi),h₂ p⟩
    · intro h
      refine ⟨fun i hi => ?_,fun p => (h p).2⟩
      simpa using (h (fun x => decide (x = f i))).1 i hi

theorem flat_blocks (K : Type) (xs : List Bool) (f : ℕ → K) :
    FlatOn (blocks (xs ++ [true])) f ↔ ∀ i ≤ xs.length, f (reverseBlock xs i) = f i := by
  classical
  rw [flat_tests,blocks_complete, reverse_bit]
  simp only [flat_full,bitWord,List.length_map,Function.comp_apply]
  constructor
  · intro h i hi
    simpa using h (fun x => decide (x = f i)) i hi
  · exact fun h p i hi => congrArg p (h i hi)

end Seaweed.JR
