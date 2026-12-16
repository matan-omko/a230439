import IndexOne.MatrixSeaweed
import IndexOne.CascadeLimitFamily
import IndexOne.StandardCoroot

/-! # Uniform positive root coordinates for types B, C and D -/
noncomputable section
namespace Seaweed.Standard.Fold
open Family Seaweed.Classical Matrix
abbrev Row (r : ℕ) := Composition (r+1)
inductive Tag (r : ℕ) where
  | diff (i j : Fin r)
  | plus (i j : Fin r)
  | tip (i : Fin r)
  deriving DecidableEq, Fintype

variable {r : ℕ}
def Valid (X : Family) : Tag r → Prop
  | .diff i j | .plus i j => i < j
  | .tip _ => X = .B ∨ X = .C

def path (a : Row r) (i j : ℕ) : Prop :=
  ∀ k : Fin r, i ≤ k.val → k.val < j → a k = false

def On (X : Family) (a : Row r) : Tag r → Prop
  | .diff i j => path a i j
  | .plus i j => if X = .D then path a i (r-2) ∧ path a (r-1) r ∧
       (j.val + 1 = r ∨ path a (r-2) (r-1)) else path a i r
  | .tip i => path a i r

abbrev Pos (X : Family) (a : Row r) := {t : Tag r // Valid X t ∧ On X a t}
abbrev Signed (X : Family) (p : Pair r) := Pos X p.1 ⊕ Pos X p.2
abbrev Sea (K : Type) [Field K] (X : Family) (p : Pair r) := ↥(algebra K X r p)
abbrev H (K : Type) [Field K] (r : ℕ) := RootSpace K r
variable (K : Type) [Field K] (X : Family)

def root : Tag r → H K r
  | .diff i j => coord K r i.val - coord K r j.val
  | .plus i j => coord K r i.val + coord K r j.val
  | .tip i => if X = .C then (2 : K) • coord K r i.val else coord K r i.val

def vec : Tag r → Mat K X r
  | .diff i j => unit K X r i j - unit K X r (mirror X r j) (mirror X r i)
  | .plus i j => if X = .C then unit K X r i (mirror X r j) + unit K X r j (mirror X r i)
       else unit K X r i (mirror X r j) - unit K X r j (mirror X r i)
  | .tip i => if X = .C then unit K X r i (mirror X r i)
       else unit K X r i r - unit K X r r (mirror X r i)

def signedVec (p : Pair r) : Signed X p → Mat K X r :=
  Sum.elim (fun x => vec K X x.val) (fun x => (vec K X x.val)ᵀ)
def basisVec (p : Pair r) : Fin r ⊕ Signed X p → Mat K X r :=
  Sum.elim (diagonal K X r) (signedVec K X p)
def readH (m : Mat K X r) : H K r := ∑ i : Fin r, m ⟨i.val,by cases X <;> simp [size] <;> omega⟩
  ⟨i.val,by cases X <;> simp [size] <;> omega⟩ • coord K r i.val
def get (m : Mat K X r) (i j : ℕ) :=
  if hi : i < size X r then if hj : j < size X r then m ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
def pivot (X : Family) : Tag r → ℕ × ℕ
  | .diff i j => (i.val,j.val)
  | .plus i j => (i.val,mirror X r j)
  | .tip i => (i.val,if X = .C then mirror X r i else r)
def read (m : Mat K X r) (x : Tag r) := get K X m (pivot X x).1 (pivot X x).2
def hm (z : H K r) : Mat K X r := ∑ i : Fin r, z (Pi.basisFun K (Fin r) i) • diagonal K X r i

end Seaweed.Standard.Fold
