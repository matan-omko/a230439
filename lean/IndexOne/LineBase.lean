import IndexOne.MatrixSeaweed
import IndexOne.CascadeLimitFamily

/-! # Intervals and matrix units in type A -/
noncomputable section
namespace Seaweed.Standard.Line
open Family Seaweed.Classical
abbrev V (r : ℕ) := Fin (r+1)
abbrev Row (r : ℕ) := Composition (r+1)
variable {r : ℕ}
def Link (a : Row r) (i j : V r) : Prop :=
  ∀ k : Fin r, i.val ≤ k.val → k.val < j.val → a k = false
def rev (a : Row r) (i : V r) := MaskBridge.row (n := r+1) a i
abbrev Edge (a : Row r) := {z : V r × V r // z.1 < z.2 ∧ Link a z.1 z.2}
abbrev Mid (a : Row r) := {x : Edge a // rev a x.val.1 = x.val.2}
abbrev Off (a : Row r) := {x : Edge a // rev a x.val.1 ≠ x.val.2}
abbrev Signed (p : Pair r) := Edge p.1 ⊕ Edge p.2
abbrev Mids (p : Pair r) := Mid p.1 ⊕ Mid p.2
abbrev Offs (p : Pair r) := Off p.1 ⊕ Off p.2
def ends (p : Pair r) : Signed p → V r × V r :=
  Sum.elim (fun x => x.val) (fun x => x.val.swap)
def midEdge (p : Pair r) : Mids p → Signed p := Sum.map Subtype.val Subtype.val
def offEdge (p : Pair r) : Offs p → Signed p := Sum.map Subtype.val Subtype.val
def ungroup (p : Pair r) : Mids p ⊕ Offs p → Signed p :=
  Sum.elim (midEdge p) (offEdge p)
variable (K : Type) [Field K]
def root (i j : V r) : RootSpace K r := coord K r i.val - coord K r j.val
def atom (i j : V r) : Mat K .A r := unit K .A r i.val j.val
def vec (p : Pair r) (x : Signed p) := atom K (ends p x).1 (ends p x).2
def diag (r : ℕ) (i : Fin r) : Mat K .A r :=
  atom K i.castSucc i.castSucc - ((r+1 : ℕ) : K)⁻¹ • (1 : Mat K .A r)
def basisVec (p : Pair r) : Fin r ⊕ Signed p → Mat K .A r := Sum.elim (diag K r) (vec K p)
end Seaweed.Standard.Line
