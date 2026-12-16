import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Prod

/-!
# A single rank-one reflection

The vector and the functional are separate arguments. In the applications
they are normalized by α(v) = 2.
-/

noncomputable section
namespace Seaweed.Weyl
open Module

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]

def simple (v : H) (α : Dual K H) : End K H :=
  LinearMap.id - α.smulRight v

@[simp] theorem simple_apply (v : H) (α : Dual K H) (x : H) :
    simple v α x = x - α x • v := rfl

end Seaweed.Weyl
