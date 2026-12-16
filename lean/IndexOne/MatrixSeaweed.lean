import IndexOne.LieTransfer
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Standard seaweeds as concrete matrix Lie algebras

Generate by the full diagonal Cartan and the indicated positive and
negative simple root matrices. The second row chooses transposes. The
orthogonal and symplectic coordinates are ordered from the outside in,
then reflected. In D the penultimate root is a difference and the last
is the sum at the fork. A true bit always means omitted.
-/
noncomputable section
namespace Seaweed.Standard
open Family Matrix LieSubalgebra

def size : Family → ℕ → ℕ
  | .A, r => r+1
  | .B, r => 2*r+1
  | .C, r => 2*r
  | .D, r => 2*r

abbrev Mat (K : Type) (X : Family) (r : ℕ) := Matrix (Fin (size X r)) (Fin (size X r)) K

variable (K : Type) [Field K]

/-- The matrix unit with zero extension for a missing index. -/
def unit (X : Family) (r i j : ℕ) : Mat K X r :=
  Matrix.of fun a b => if a.val = i ∧ b.val = j then 1 else 0

def mirror (X : Family) (r j : ℕ) := size X r - 1 - j

def diagonal (X : Family) (r : ℕ) (i : Fin r) : Mat K X r :=
  let j := if X = .A then r else mirror X r i
  unit K X r i i - unit K X r j j

def positive (X : Family) (r : ℕ) (i : Fin r) : Mat K X r :=
  let e := unit K X r
  let m := mirror X r
  if X = .A then e i (i.val+1)
  else if X = .C ∧ i.val+1 = r then e i (m i)
  else if X = .D ∧ i.val+1 = r then e (r-2) (m i) - e i (m (r-2))
  else e i (i.val+1) - e (m (i.val+1)) (m i)

def generators (X : Family) (r : ℕ) (p : Pair r) : Set (Mat K X r) :=
  Set.range (diagonal K X r) ∪
    positive K X r '' {i | p.1 i = false} ∪
    (fun i => (positive K X r i)ᵀ) '' {i | p.2 i = false}

def algebra (X : Family) (r : ℕ) (p : Pair r) : LieSubalgebra K (Mat K X r) :=
  LieSubalgebra.lieSpan K _ (generators K X r p)

def family : Family.Realization K := fun X r p =>
  { space := ↥(algebra K X r p)
    instRing := inferInstance
    instAlg := inferInstance
    instFin := inferInstance }

theorem index_realization (X : Family) (r : ℕ) (p : Pair r) :
    Family.lieIndex (family K) X r p = Kirillov.index K ↥(algebra K X r p) := rfl

theorem diagonal_mem (X : Family) (r : ℕ) (p : Pair r) (i : Fin r) :
    diagonal K X r i ∈ algebra K X r p :=
  LieSubalgebra.subset_lieSpan (s := generators K X r p) (Or.inl (Or.inl ⟨i,rfl⟩))

theorem positive_mem (X : Family) (r : ℕ) (p : Pair r) (i : Fin r) (hi : p.1 i = false) :
    positive K X r i ∈ algebra K X r p :=
  LieSubalgebra.subset_lieSpan (s := generators K X r p) (Or.inl (Or.inr ⟨i,hi,rfl⟩))

theorem negative_mem (X : Family) (r : ℕ) (p : Pair r) (i : Fin r) (hi : p.2 i = false) :
    (positive K X r i)ᵀ ∈ algebra K X r p :=
  LieSubalgebra.subset_lieSpan (s := generators K X r p) (Or.inr ⟨i,hi,rfl⟩)

end Seaweed.Standard
