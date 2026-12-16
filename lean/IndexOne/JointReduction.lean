import IndexOne.JRLists
import IndexOne.JRWords
/-! Last-joint factorization for the original reductions on unsplit words.
No terminal code, marked path assumption or prescribed split data occurs
in the whole-word tests. -/
namespace Seaweed.JR
open TypeC (parts accepts)
open TypeD (reduce)
open Cert (parts_append sum_ends parts_le parts_pos)

private theorem cut_law (t : Option ℕ) {b : Bool} {u v : Word}
    (he : Ends b u) (hs : Starts (!b) v) :
    test t (u++v).length (parts b 0 (u++v)) (parts (!b) 0 (u++v)) = true ↔
      Path u ∧ test t v.length (parts b 0 v) (parts (!b) 0 v) = true := by
  obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp hs
  have h₁ : parts b 0 (u ++ some (!b) :: w) =
      parts b 0 u ++ parts b 0 (some (!b) :: w) := by
    rw [parts_append, sum_ends he, Nat.zero_add, Nat.sub_self]
  have h₂ : parts (!b) 0 (u ++ some (!b) :: w) =
      complete (!b) u ++ parts (!b) 0 w := by
    unfold complete
    rw [show u ++ some (!b) :: w = (u ++ [some (!b)]) ++ w by simp,
      parts_append, sum_ends (show Ends (!b) (u ++ [some (!b)]) by simp [Ends]),
      Nat.zero_add, Nat.sub_self]
  have h₃ : parts (!b) 0 (some (!b) :: w) = 1 :: parts (!b) 0 w := by
    simp [parts]
  have hl := parts_le b 0 (some (!b) :: w)
  rw [Nat.zero_add] at hl
  rw [h₁,h₂,h₃,← conn_path b he]
  exact split_lists t _ _ _ _ _ _ parts_pos parts_pos parts_pos parts_pos
    (by rw [complete_sum,sum_ends he]) (by rw [List.length_append,sum_ends he]; omega) hl

theorem test_joint (t : Option ℕ) {u v : Word} (j : Joint u v) :
    test t (u++v).length (parts true 0 (u++v)) (parts false 0 (u++v)) = true ↔
      Path u ∧ test t v.length (parts true 0 v) (parts false 0 v) = true := by
  obtain ⟨b,he,hs⟩ := j
  cases b
  · rw [test_swap t (u++v).length,test_swap t v.length]
    exact cut_law t he hs
  · exact cut_law t he hs

theorem C_joint {u v : Word} (j : Joint u v) :
    accepts (u++v).length (parts true 0 (u++v)) (parts false 0 (u++v)) = true ↔
      Path u ∧ accepts v.length (parts true 0 v) (parts false 0 v) = true :=
  test_joint none j

theorem D_joint (t : ℕ) {u v : Word} (j : Joint u v) :
    reduce t (u++v).length (parts true 0 (u++v)) (parts false 0 (u++v)) = true ↔
      Path u ∧ reduce t v.length (parts true 0 v) (parts false 0 v) = true :=
  test_joint (some t) j

end Seaweed.JR
