import IndexOne.DFork
import IndexOne.DCross
import IndexOne.JointReduction
import IndexOne.TerminalCodes

/-!
# All ordered pairs of omitted root sets in type D

The test is independent of any chosen break, script, packet or sign.
A successful pair has either two full rows with opposite fork choices,
or a single full row and a tail tested by the Euclidean reduction.
-/
noncomputable section
namespace Seaweed.TypeD

def RootTest (n : ℕ) (p : TypeB.Pair n) : Prop := Cross n p ∨ Single n p

def rootPairs (n : ℕ) := Nat.card {p : TypeB.Pair n // RootTest n p}

theorem exclusive {n : ℕ} {p : TypeB.Pair n} (h : Cross n p) : ¬ Single n p := by
  obtain ⟨u,b,e⟩ := cross_fork h
  exact fun g => single_fork g e

private def combine (n : ℕ) : {p : TypeB.Pair n // Cross n p} ⊕
    {p : TypeB.Pair n // Single n p} → {p : TypeB.Pair n // RootTest n p}
  | .inl p => ⟨p.val,.inl p.property⟩
  | .inr q => ⟨q.val,.inr q.property⟩

private theorem combine_bijective (n : ℕ) : Function.Bijective (combine n) := by
  constructor
  · intro p q h
    have e := congrArg Subtype.val h
    rcases p with p | p <;> rcases q with q | q <;> dsimp only [combine] at e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact (exclusive p.property (e.symm ▸ q.property)).elim
    · exact (exclusive q.property (e ▸ p.property)).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  · rintro ⟨p,h|h⟩
    · exact ⟨.inl ⟨p,h⟩,rfl⟩
    · exact ⟨.inr ⟨p,h⟩,rfl⟩

theorem rootPairs_eq (n : ℕ) : rootPairs n = ordered n := by
  have hj : DJointLaw := by
    intro u v j t
    exact JR.D_joint t j
  unfold rootPairs
  rw [← Nat.card_congr (Equiv.ofBijective _ (combine_bijective n)),
    Nat.card_sum, cross_card, single_card, raw_board_count Cert.d_complete hj]

end Seaweed.TypeD
