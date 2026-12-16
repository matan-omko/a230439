import IndexOne.BCDBase

/-! # Generating brackets for classical matrix root vectors -/
namespace Seaweed.Standard.Fold
open Family Matrix
variable (K : Type) [Field K] {r : ℕ}

set_option maxHeartbeats 1600000

theorem diff_diff (X : Family) (hx : X ≠ .A) (i j k : Fin r) (h : i ≠ k) :
    ⁅vec K X (.diff i j),vec K X (.diff j k)⁆ = vec K X (.diff i k) := by
  rw [Ring.lie_def]
  have hne : i.val ≠ k.val := mt Fin.ext h
  cases X <;> try contradiction
  all_goals
    simp (disch := omega) [vec,mul_sub,sub_mul,unit_mul_unit,mirror,size,if_pos,if_neg]

theorem diff_tip_B (i j : Fin r) :
    ⁅vec K .B (.diff i j),vec K .B (.tip j)⁆ = vec K .B (.tip i) := by
  rw [Ring.lie_def]
  simp (disch := omega) [vec,mul_sub,sub_mul,unit_mul_unit,mirror,size,if_pos,if_neg]

theorem tip_tip_B (i j : Fin r) :
    ⁅vec K .B (.tip j),vec K .B (.tip i)⁆ = vec K .B (.plus i j) := by
  rw [Ring.lie_def]
  simp (disch := omega) [vec,mul_sub,sub_mul,unit_mul_unit,mirror,size,if_pos,if_neg]
  abel

theorem diff_tip_C (i j : Fin r) :
    ⁅vec K .C (.diff i j),vec K .C (.tip j)⁆ = vec K .C (.plus i j) := by
  rw [Ring.lie_def]
  simp (disch := omega) [vec,mul_sub,sub_mul,unit_mul_unit,mirror,size,if_pos,if_neg]

theorem diff_plus_C (i j : Fin r) (h : i ≠ j) :
    ⁅vec K .C (.diff i j),vec K .C (.plus i j)⁆ = (2 : K) • vec K .C (.tip i) := by
  rw [Ring.lie_def,two_smul K]
  have hne : i.val ≠ j.val := mt Fin.ext h
  simp (disch := omega) [vec,mul_sub,sub_mul,mul_add,add_mul,unit_mul_unit,mirror,size,if_pos,if_neg]

theorem diff_plus_left (X : Family) (hx : X ≠ .A) (i j k : Fin r) (h : j ≠ k) :
    ⁅vec K X (.diff i j),vec K X (.plus j k)⁆ = vec K X (.plus i k) := by
  rw [Ring.lie_def]
  have hne : j.val ≠ k.val := mt Fin.ext h
  cases X <;> try contradiction
  all_goals
    simp (disch := omega)
      [vec,mul_sub,sub_mul,mul_add,add_mul,unit_mul_unit,mirror,size,if_pos,if_neg]

theorem diff_plus_right (X : Family) (hx : X ≠ .A) (i j k : Fin r) (h : i ≠ k) :
    ⁅vec K X (.diff j k),vec K X (.plus i k)⁆ = vec K X (.plus i j) := by
  rw [Ring.lie_def]
  have hne : i.val ≠ k.val := mt Fin.ext h
  cases X <;> try contradiction
  all_goals
    simp (disch := omega)
      [vec,mul_sub,sub_mul,mul_add,add_mul,unit_mul_unit,mirror,size,if_pos,if_neg]
    abel

end Seaweed.Standard.Fold
