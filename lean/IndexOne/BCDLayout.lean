import IndexOne.BCDBase

/-! # Completed intervals and the remaining classical tail -/
namespace Seaweed.Standard.Fold
open Family RootBits Seaweed.Classical
variable {r : ℕ}
def chunks (X : Family) (a : Row r) :=
  blocks (if X = .D then dCuts (List.ofFn a) else List.ofFn a)
def twist (X : Family) (a : Row r) :=
  if X = .D then dSign (List.ofFn a) else false

def Block : List ℕ → ℕ → ℕ → ℕ → Prop
  | [], _, _, _ => False
  | n::ns, d, i, j => (d ≤ i ∧ j < d+n) ∨ Block ns (d+n) i j
def Arc : List ℕ → ℕ → ℕ → ℕ → Prop
  | [], _, _, _ => False
  | n::ns, d, i, j => (d ≤ i ∧ i + j + 1 = d+d+n) ∨ Arc ns (d+n) i j

def ordinary (s : Bool) (i j : Fin r) : Tag r :=
  if s = true ∧ j.val+1 = r then .plus i j else .diff i j

def basic (P : ℕ → ℕ → Prop) (s : Bool) (t : Tag r) : Prop :=
  ∃ i j : Fin r, i < j ∧ P i.val j.val ∧ t = ordinary s i j

def start : Tag r → ℕ
  | .diff i _ | .plus i _ | .tip i => i.val

def tailMid (X : Family) (d : ℕ) : Tag r → Prop
  | .diff i j | .plus i j => X ≠ .C ∧ d ≤ i.val ∧ (i.val-d)%2 = 0 ∧ j.val=i.val+1
  | .tip i => d ≤ i.val ∧ (X = .C ∨ (X = .B ∧ i.val+1=r ∧ (i.val-d)%2=0))

def InRow (X : Family) (a : Row r) (t : Tag r) : Prop :=
  basic (Block (chunks X a) 0) (twist X a) t ∨ (Valid X t ∧ (chunks X a).sum ≤ start t)
def Center (X : Family) (a : Row r) (t : Tag r) : Prop :=
  basic (Arc (chunks X a) 0) (twist X a) t ∨ tailMid X (chunks X a).sum t
abbrev Mid (X : Family) (a : Row r) := {x : Pos X a // Center X a x.val}
abbrev Off (X : Family) (a : Row r) := {x : Pos X a // ¬ Center X a x.val}
end Seaweed.Standard.Fold
