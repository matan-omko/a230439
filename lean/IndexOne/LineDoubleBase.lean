import IndexOne.LineReindex
import IndexOne.LieIndexTheorem
import IndexOne.LineLabels
import IndexOne.LineLayer

/-! # Doubled block coordinates for type A -/
noncomputable section
namespace Seaweed.Standard.Line
open Family Seaweed.Classical Module
open scoped Classical
variable (K : Type) [Field K] {r : ℕ}

abbrev Levi (a : Row r) := ↥(algebra K .A r (a,a))
abbrev Both (p : Pair r) := Levi K p.1 × Levi K p.2
abbrev Sea (p : Pair r) := ↥(algebra K .A r p)
abbrev H (K : Type) [Field K] (r : ℕ) := RootSpace K r
abbrev Coords (p : Pair r) := Transverse.Double (H K r) (Signed p → K) (Signed p → K)

def readH (m : Mat K .A r) : H K r := ∑ i : Fin r, m i.castSucc i.castSucc • coord K r i.val

def entry (z : H K r) (i : V r) : K :=
  if h : i.val < r then z (Pi.basisFun K (Fin r) ⟨i.val,h⟩)
  else - ∑ k : Fin r, z (Pi.basisFun K (Fin r) k)

def hm (z : H K r) : Mat K .A r := Matrix.diagonal (entry K z)

def linked (a : Row r) (i j : V r) : Prop := Link a i j ∧ Link a j i

def clip (a : Row r) (m : Mat K .A r) : Mat K .A r :=
  by classical exact Matrix.of fun i j => if linked a i j then m i j else 0

def readAll (p : Pair r) (x : Both K p) : Coords K p :=
  ((readH K x.1.val,readH K x.2.val),
   Sum.elim (fun i => x.1.val i.val.1 i.val.2) (fun i => x.2.val i.val.2 i.val.1),
   Sum.elim (fun i => x.1.val i.val.2 i.val.1) (fun i => x.2.val i.val.1 i.val.2))

def readSea (p : Pair r) (x : Sea K p) : H K r × (Signed p → K) :=
  (readH K x.val,fun i => x.val (ends p i).1 (ends p i).2)


def midH (a : Row r) (i : Mid a) := root K i.val.val.1 i.val.val.2

def getEntry (i : V r) : Dual K (H K r) where
  toFun z := entry K z i
  map_add' x y := by simp only [entry]; split <;> simp [Finset.sum_add_distrib,neg_add,add_comm]
  map_smul' c x := by simp only [entry]; split <;> simp [Finset.mul_sum]

def midα (a : Row r) (i : Mid a) : Dual K (H K r) :=
  getEntry K i.val.val.1 - getEntry K i.val.val.2


instance bothRing (p : Pair r) : LieRing (Both K p) where
  bracket x y := (⁅x.1,y.1⁆,⁅x.2,y.2⁆)
  add_lie x y z := Prod.ext (add_lie x.1 y.1 z.1) (add_lie x.2 y.2 z.2)
  lie_add x y z := Prod.ext (lie_add x.1 y.1 z.1) (lie_add x.2 y.2 z.2)
  lie_self x := Prod.ext (lie_self x.1) (lie_self x.2)
  leibniz_lie x y z := Prod.ext (leibniz_lie x.1 y.1 z.1) (leibniz_lie x.2 y.2 z.2)

instance bothAlg (p : Pair r) : LieAlgebra K (Both K p) where
  lie_smul t x y := Prod.ext (lie_smul t x.1 y.1) (lie_smul t x.2 y.2)

end Seaweed.Standard.Line
