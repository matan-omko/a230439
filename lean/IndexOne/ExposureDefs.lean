import IndexOne.TypeC
namespace Seaweed.Cert

def odds (xs : List ℕ) := (xs.map (· % 2)).sum

def gap (a b : ℕ) := a - b + (b-a)

def Exposed (w : Word) : Prop :=
  ∀ p : Word, p <+: w →
    odds (TypeC.parts true 0 p) + odds (TypeC.parts false 0 p) ≤
      gap (TypeC.parts true 0 p).sum (TypeC.parts false 0 p).sum

end Seaweed.Cert
