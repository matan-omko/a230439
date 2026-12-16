import IndexOne.ExposureDefs
import IndexOne.JRPal

/-!
# Forest criterion for a pair of partial rows

An invariant Boolean function is constant on each component. The pins
start at the end of the short row. Requiring any invariant function
vanishing on the pins to vanish everywhere detects components missing
the pins. Counting edges with multiplicity imposes the remaining condition.
-/
namespace Seaweed.Cert

def Anchored (xs ys : List ℕ) (p : ℕ) : Prop :=
  ∀ f : ℕ → Bool, JR.Flat xs f → JR.Flat ys f →
    (∀ i, min xs.sum ys.sum ≤ i → i < min xs.sum ys.sum + p → f i = false) →
    ∀ i, i < max xs.sum ys.sum → f i = false

def edges (xs : List ℕ) := (xs.map (· / 2)).sum

def Forest (xs ys : List ℕ) (p : ℕ) : Prop :=
  Anchored xs ys p ∧ edges xs + edges ys + p = max xs.sum ys.sum

end Seaweed.Cert
