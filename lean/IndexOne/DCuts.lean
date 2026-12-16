import IndexOne.DRoot
import IndexOne.ClassicalRows

/-!
# Independent row decoding in type D

Reading each row separately gives the same single-full test as the
reversible change of columns used by the counting bijection.
-/
namespace Seaweed.TypeD
open CutPair (columns)
open RootBits (blocks rows)
open Seaweed.Classical (dCuts dCuts_last ends_pair blocks_full blocks_short)

private theorem late_sum (u : List Bool) :
    u.length + 1 ≤ (blocks (u ++ [true,false])).sum := by
  rw [show u ++ [true,false] = (u ++ [true]) ++ [false] by simp,
    Classical.blocks_blank, Classical.blocks_last]

theorem single_cuts {n : ℕ} (hn : 2 ≤ n) (p : TypeB.Pair n) :
    Single n p ↔
    let xs := blocks (dCuts (List.ofFn p.1))
    let ys := blocks (dCuts (List.ofFn p.2))
    let t := n - min xs.sum ys.sum
    max xs.sum ys.sum = n ∧ 2 ≤ t ∧ reduce t n xs ys = true := by
  have hw := (columns n p).property
  obtain ⟨u,⟨a,b⟩,⟨c,d⟩,e⟩ := ends_pair (show 2 ≤ (columns n p).val.length from by rwa [hw])
  obtain ⟨h₁,h₂⟩ := rows n p
  unfold Single
  rw [← h₁, ← h₂, e]
  rw [e] at hw
  simp only [List.length_append,List.length_cons,List.length_nil] at hw
  have h₁ := late_sum (u.map Prod.fst)
  have h₂ := late_sum (u.map Prod.snd)
  simp only [List.length_map] at h₁ h₂
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [normalize,forkSign,blocks_full] <;> omega

theorem cross_full {n : ℕ} {p : TypeB.Pair n} (h : Cross n p) :
    (blocks (dCuts (List.ofFn p.1))).sum = n ∧
    (blocks (dCuts (List.ofFn p.2))).sum = n := by
  obtain ⟨u,b,e⟩ := cross_fork h
  have hw := (columns n p).property
  rw [e] at hw
  obtain ⟨h₁,h₂⟩ := rows n p
  rw [← h₁, ← h₂, e]
  cases b <;> simp [blocks_full] at hw ⊢ <;> exact hw

end Seaweed.TypeD
