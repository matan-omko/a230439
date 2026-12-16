import IndexOne.MatrixSeaweed
import IndexOne.CascadeLimitFamily

/-! # Classical simple roots in the same coordinates as the cascades -/
noncomputable section
namespace Seaweed.Standard
open Family Seaweed.Classical

def simpleRoot (K : Type) [Field K] (X : Family) (r : ℕ) (i : Fin r) : RootSpace K r :=
  if X = .C ∧ i.val+1 = r then (2 : K) • coord K r i
  else if X = .D ∧ i.val+1 = r then coord K r (r-2) + coord K r i
  else coord K r i - coord K r (i.val+1)

end Seaweed.Standard
