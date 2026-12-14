import Std

/-! A word on three letters records the internal cuts of two compositions.
    Positions without a cut are none. A letter some b is a cut in row b.
    Vertices are numbered from 0 to w.length, inclusive. -/
namespace Seaweed

abbrev Letter := Option Bool
abbrev Word := List Letter

def Starts (b : Bool) (w : Word) : Prop := w.head? = some (some b)
def Ends (b : Bool) (w : Word) : Prop := w.getLast? = some (some b)
def Joint (u v : Word) : Prop := ∃ b : Bool, Ends b u ∧ Starts (!b) v
def Irred (w : Word) : Prop := ∀ u v, w = u ++ v → ¬Joint u v
def swap (w : Word) : Word := w.map (Option.map Bool.not)

def oddRow (b : Bool) (p : Bool) : Word → Nat
  | [] => if p then 1 else 0
  | a :: w => if a = some b then (if p then 1 else 0) + oddRow b true w
              else oddRow b (!p) w

def Total (w : Word) := oddRow true true w + oddRow false true w

def run (r : Bool) : Word → Nat
  | [] => 0
  | a :: w => if a = some r then 0 else run r w + 1

def revAt (r : Bool) (w : Word) (i : Nat) : Nat :=
  i - run r (w.take i).reverse + run r (w.drop i)

def Connected (w : Word) : Prop := ∀ f : Nat → Bool,
  (∀ r i, i ≤ w.length → f (revAt r w i) = f i) → ∀ i, i ≤ w.length → f i = f 0

def Path (w : Word) : Prop := Connected w ∧ Total w = 2

end Seaweed
