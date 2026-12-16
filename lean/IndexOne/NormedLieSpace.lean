import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.RCLike.Basic

/-!
# Compatible normed and Lie structures

The structures share their additive group and scalar action by construction.
No continuity hypothesis on the bracket is imposed.
-/
namespace Seaweed

/-- Compatible normed and Lie structures, without a bracket norm bound. -/
class NormedLieRing (D : Type*) extends NormedAddCommGroup D, LieRing D

/-- The two scalar actions coincide. -/
class NormedLieSpace (K D : Type*) [RCLike K] [NormedLieRing D] extends
    NormedSpace K D, LieAlgebra K D

end Seaweed
