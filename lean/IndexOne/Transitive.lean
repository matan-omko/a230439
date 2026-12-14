import IndexOne.Base
import Mathlib.Logic.Function.Iterate

namespace Seaweed

def TransitiveWord (w : Word) : Prop :=
  ∀ i j : ℕ, i ≤ w.length → j ≤ w.length → ∃ k : ℕ, (revAt true w ∘ revAt false w)^[k] i = j

end Seaweed
