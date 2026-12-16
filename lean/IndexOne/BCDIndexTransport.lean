import IndexOne.BCDTransport
import IndexOne.MatrixCanonical

/-! # The index formula in Mathlib's split classical matrix algebras

A Lie equivalence identifies the coadjoint stabilizers for corresponding
functionals. Applying this to the restricted classical equivalences
transports the formula for every pair, in the row order used by the
matrix generators (positive roots first).
-/

noncomputable section

namespace Seaweed.Kirillov
open Module

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]

def stabilizerEquiv (e : L ≃ₗ⁅K⁆ M) (f : Dual K M) :
    stabilizer (f.comp e.toLinearEquiv.toLinearMap) ≃ₗ[K] stabilizer f := by
  refine e.toLinearEquiv.ofSubmodules _ _ ?_
  ext x
  rw [Submodule.mem_map_equiv,mem_stabilizer,mem_stabilizer]
  change (∀ y, f (e ⁅e.symm x,y⁆) = 0) ↔ _
  simp only [LieEquiv.map_lie,LieEquiv.apply_symm_apply]
  constructor
  · intro h y
    obtain ⟨z,rfl⟩ := e.surjective y
    exact h z
  · exact fun h z => h (e z)

variable [FiniteDimensional K L] [FiniteDimensional K M]

private theorem index_le_of_equiv (e : L ≃ₗ⁅K⁆ M) : index K L ≤ index K M := by
  obtain ⟨f,h⟩ := index_attained K M
  exact (index_le _).trans_eq ((stabilizerEquiv e f).finrank_eq.trans h)

theorem index_equiv (e : L ≃ₗ⁅K⁆ M) : index K L = index K M :=
  le_antisymm (index_le_of_equiv e) (index_le_of_equiv e.symm)

end Seaweed.Kirillov

namespace Seaweed.Standard.Fold
open Family Module

variable (K : Type) [Field K] [CharZero K] {r : ℕ}

theorem seaSp_index (hr : Family.C.startsAt ≤ r) (p : Pair r) :
    Kirillov.index K ↥(seaSp K p) =
      (r - finrank K (spans K .C r p.1 ⊔ spans K .C r p.2 : Classical.RootSpan K r)) +
      finrank K (spans K .C r p.1 ⊓ spans K .C r p.2 : Classical.RootSpan K r) :=
  (Kirillov.index_equiv (seaEquivSp K hr p)).symm.trans (tyj K .C r hr p)

theorem seaTypeD_index (hr : Family.D.startsAt ≤ r) (p : Pair r) :
    Kirillov.index K ↥(seaTypeD K p) =
      (r - finrank K (spans K .D r p.1 ⊔ spans K .D r p.2 : Classical.RootSpan K r)) +
      finrank K (spans K .D r p.1 ⊓ spans K .D r p.2 : Classical.RootSpan K r) :=
  (Kirillov.index_equiv (seaEquivTypeD K hr p)).symm.trans (tyj K .D r hr p)

theorem seaTypeB_index (hr : Family.B.startsAt ≤ r) (p : Pair r) :
    Kirillov.index K ↥(seaTypeB K p) =
      (r - finrank K (spans K .B r p.1 ⊔ spans K .B r p.2 : Classical.RootSpan K r)) +
      finrank K (spans K .B r p.1 ⊓ spans K .B r p.2 : Classical.RootSpan K r) :=
  (Kirillov.index_equiv (seaEquivTypeB K hr p)).symm.trans (tyj K .B r hr p)

end Seaweed.Standard.Fold
