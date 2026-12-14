import IndexOne.Words
import Mathlib.SetTheory.Cardinal.Finite

namespace Seaweed

noncomputable def count (P : Word → Prop) (n : ℕ) := Nat.card {w : Word // w.length = n ∧ P w}

noncomputable def F := count Path
noncomputable def G := count fun w => Path w ∧ Irred w
noncomputable def V := count fun w => Path w ∧ Starts true w
noncomputable def E := count fun w => Path w ∧ Irred w ∧ Starts true w
noncomputable def M := count fun w => Path w ∧ Irred w ∧ Starts true w ∧ ∃ b, Ends b w

end Seaweed
