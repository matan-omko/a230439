import IndexOne.LineDoubleBase

/-! # Norms in the doubled interval algebra -/
noncomputable section
namespace Seaweed.Standard.Line
open Family
variable (K : Type) [RCLike K] {r : ℕ} (p : Pair r)
private def E := (Module.finBasis K (Both K p)).equivFun

instance bothNormedRing : NormedLieRing (Both K p) :=
  { NormedAddCommGroup.induced _ _ (E K p) (E K p).injective, bothRing K p with }

instance bothNormedSpace : NormedLieSpace K (Both K p) :=
  { NormedSpace.induced K _ _ (E K p), bothAlg K p with }

end Seaweed.Standard.Line
