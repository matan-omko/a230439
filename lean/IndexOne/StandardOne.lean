import IndexOne.StandardOneLie
import IndexOne.StandardCartan

/-!
# The standard matrix realization in rank one

The equality between the Lie index and the cascade expression holds
here without a transfer hypothesis. All four ordered inputs are covered
in types A, B and C.
-/
namespace Seaweed.Standard
open Family
noncomputable section

variable (K : Type) [Field K] [CharZero K]

private theorem one_row (a : Composition (1+1)) : a = fun _ => a 0 := by
  funext i
  exact congrArg a (Fin.eq_zero i)

/-- The actual matrix Lie algebra index equals the rank expression at rank one. -/
theorem index_one (X : Family) (hr : X.startsAt ≤ 1) (p : Pair 1) :
    Kirillov.index K (algebra K X 1 p) = X.index K 1 p := by
  rcases p with ⟨a,b⟩
  rw [one_row a,one_row b]
  cases a 0 <;> cases b 0
  · rw [index_same]
    exact One.full_one hr rfl rfl
  · rw [One.upper_zero hr rfl rfl]
    symm
    apply (Family.executable K X 1 hr _).mp
    cases X <;> first | decide | contradiction
  · rw [One.lower_zero hr rfl rfl]
    symm
    apply (Family.executable K X 1 hr _).mp
    cases X <;> first | decide | contradiction
  · exact cartan_eq K X 1

theorem lieIndex_one (X : Family) (hr : X.startsAt ≤ 1) (p : Pair 1) :
    Family.lieIndex (family K) X 1 p = X.index K 1 p := index_one K X hr p

/-- Exactly one omitted simple root across the two rows gives index zero. -/
theorem values_one (X : Family) (hr : X.startsAt ≤ 1) (p : Pair 1) :
    Family.lieIndex (family K) X 1 p = if p.1 0 = p.2 0 then 1 else 0 := by
  rcases p with ⟨a,b⟩
  rw [one_row a,one_row b]
  cases a 0 <;> cases b 0
  · exact One.full_one hr rfl rfl
  · exact One.upper_zero hr rfl rfl
  · exact One.lower_zero hr rfl rfl
  · exact index_cartan K X 1

end
end Seaweed.Standard
