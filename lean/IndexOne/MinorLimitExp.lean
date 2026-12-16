import IndexOne.NormedLieSpace
import IndexOne.MinorLimit
import IndexOne.MinorLimitBridge
import IndexOne.LieTransportBase
import IndexOne.LieComm

/-!
# Index lower bound from polynomial minors of adjoint exponentials
-/

namespace Seaweed
open Module LinearMap LieDeriv

namespace Kirillov.Lagrangian
variable {K L D : Type*} [RCLike K] [LieRing L] [LieAlgebra K L]
    [NormedLieRing D] [NormedLieSpace K D] [FiniteDimensional K L] [FiniteDimensional K D]
    {i : L →ₗ⁅K⁆ D} {B : LinearMap.BilinForm K D} (h : Lagrangian i B)

include h in
theorem index_ge_of_expEnd {δ : ℕ} (hδ : δ ≤ finrank K L)
    (hv : ∀ x : D, ∀ p ∈ minors (range i.toLinearMap) (range i.toLinearMap)
      (finrank K L - δ + 1), ev (expEnd (adj K D x)) p = 0) :
    δ ≤ index K L := by
  apply h.index_ge_of_minors hδ
  intro x
  refine ⟨fun t => expEnd (t • adj K D x), by simp, hasDerivAt_expEnd_zero _, ?_⟩
  intro t
  apply (vanish_iff_test _ _ _ _).mp
  simpa only [map_smul] using hv (t • x)

end Kirillov.Lagrangian
end Seaweed
