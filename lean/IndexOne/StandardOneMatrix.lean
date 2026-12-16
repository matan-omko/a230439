import IndexOne.MatrixSeaweed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coordinates on the actual generated rank-one matrix Lie subalgebras

The first, upper and lower entries give three coordinates in all three
models. The weight of a positive root is two in A and C and one in B.
-/
namespace Seaweed.Standard.One
open Family Matrix
noncomputable section

variable {K : Type} [Field K] (X : Family)

def scale (K : Type) [Field K] (X : Family) : K := if X = .B then 1 else 2

def triple (a b c : K) : Mat K X 1 :=
  a • diagonal K X 1 0 + b • positive K X 1 0 + c • (positive K X 1 0)ᵀ

def lo : Fin (size X 1) := ⟨0,by cases X <;> decide⟩
def hi : Fin (size X 1) := ⟨1,by cases X <;> decide⟩

theorem entries (hr : X.startsAt ≤ 1) (a b c : K) :
    triple X a b c (lo X) (lo X) = a ∧
    triple X a b c (lo X) (hi X) = b ∧
    triple X a b c (hi X) (lo X) = c := by
  cases X <;> simp [lo,hi,triple,Standard.diagonal,positive,unit,mirror,size,startsAt] at *

set_option maxHeartbeats 1500000 in
theorem bracket (hr : X.startsAt ≤ 1) (a b c d e f : K) :
    ⁅triple X a b c,triple X d e f⁆ =
      triple X (b*f-c*e) (scale K X*(a*e-b*d)) (scale K X*(c*d-a*f)) := by
  rw [Ring.lie_def]
  ext i j
  cases X
  · change Fin 2 at i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_apply,Fin.sum_univ_two,triple,Standard.diagonal,positive,unit,mirror,
        size,scale] <;> ring
  · change Fin 3 at i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_apply,Fin.sum_univ_three,triple,Standard.diagonal,positive,unit,mirror,
        size,scale] <;> ring
  · change Fin 2 at i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_apply,Fin.sum_univ_two,triple,Standard.diagonal,positive,unit,mirror,
        size,scale] <;> ring
  · simp [startsAt] at hr

end
end Seaweed.Standard.One
