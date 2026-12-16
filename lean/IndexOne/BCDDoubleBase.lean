import IndexOne.BCDLayerBase
import IndexOne.LieIndexTheorem

/-! # Coordinates of the doubled Levi algebra for signed roots -/
noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix
variable (K : Type) [Field K] (X : Family) {r : ℕ}

abbrev Levi (a : Row r) := Sea K X (r:=r) (a,a)
abbrev Both (p : Pair r) := Levi K X p.1 × Levi K X p.2
abbrev Coords (p : Pair r) := Transverse.Double (H K r) (Signed X p → K) (Signed X p → K)

def readAll (p : Pair r) (x : Both K X p) : Coords K X p :=
  ((readH K X x.1.val,readH K X x.2.val),
   Sum.elim (fun i => read K X x.1.val i.val) (fun i => read K X x.2.valᵀ i.val),
   Sum.elim (fun i => read K X x.1.valᵀ i.val) (fun i => read K X x.2.val i.val))

def readSea (p : Pair r) (x : Sea K X p) : H K r × (Signed X p → K) :=
  (readH K X x.val,Sum.elim (fun i => read K X x.val i.val) (fun i => read K X x.valᵀ i.val))

instance bothRing (p : Pair r) : LieRing (Both K X p) where
  bracket x y := (⁅x.1,y.1⁆,⁅x.2,y.2⁆)
  add_lie x y z := Prod.ext (add_lie x.1 y.1 z.1) (add_lie x.2 y.2 z.2)
  lie_add x y z := Prod.ext (lie_add x.1 y.1 z.1) (lie_add x.2 y.2 z.2)
  lie_self x := Prod.ext (lie_self x.1) (lie_self x.2)
  leibniz_lie x y z := Prod.ext (leibniz_lie x.1 y.1 z.1) (leibniz_lie x.2 y.2 z.2)

instance bothAlg (p : Pair r) : LieAlgebra K (Both K X p) where
  lie_smul t x y := Prod.ext (lie_smul t x.1 y.1) (lie_smul t x.2 y.2)

section Norm
variable (F : Type) [RCLike F] (p : Pair r)
private def E := (Module.finBasis F (Both F X p)).equivFun
instance bothNormedRing : NormedLieRing (Both F X p) :=
  { NormedAddCommGroup.induced _ _ (E X F p) (E X F p).injective, bothRing F X p with }

instance bothNormedSpace : NormedLieSpace F (Both F X p) :=
  { NormedSpace.induced F _ _ (E X F p), bothAlg F X p with }
end Norm

end Seaweed.Standard.Fold
