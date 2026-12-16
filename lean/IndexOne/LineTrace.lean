import IndexOne.LineTriples
import IndexOne.LineFrame
import IndexOne.LineLagrangian

/-! # Restricting the doubled trace to the type A Cartan subalgebra -/

noncomputable section
namespace Seaweed.Standard.Line
open Family

variable (K : Type) [RCLike K] {r : ℕ} (p : Pair r)

theorem trace_cartan (x y : H K r × H K r) :
    doubleTrace K p ((coords K p).symm (x,0)) ((coords K p).symm (y,0)) =
      cartPair K r x.1 y.1 - cartPair K r x.2 y.2 := by
  rcases x with ⟨u,v⟩
  rcases y with ⟨w,z⟩
  simp only [doubleTrace_apply,cartan_fst,cartan_snd,hm,Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal,cartPair_apply]
  rfl

theorem trace_sym (x y : Both K p) :
    doubleTrace K p x y = doubleTrace K p y x := by
  rw [doubleTrace_apply,doubleTrace_apply,Matrix.trace_mul_comm x.1.val,
    Matrix.trace_mul_comm x.2.val]

end Seaweed.Standard.Line
