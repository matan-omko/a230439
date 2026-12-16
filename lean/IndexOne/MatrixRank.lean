import IndexOne.MatrixCanonical
import IndexOne.BCDFlagFork

/-!
# The maximum rank problem on a basis of the standard seaweed

This matches the matrix definition with the minimum of stabilizer dimensions.
The maximum is attained, independently of the chosen basis.
-/
noncomputable section
namespace Seaweed
open Module Family

namespace Kirillov
variable {K L I : Type} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [Fintype I] (b : Basis I K L)

theorem maximum_rank :
    IsGreatest (Set.range fun f : Dual K L => (Matrix.of fun i j => f ⁅b i,b j⁆).rank)
      (finrank K L - index K L) := by
  rw [finrank_eq_card_basis b]
  constructor
  · obtain ⟨f,hf⟩ := index_attained K L
    refine ⟨f,?_⟩
    have hw := index_rank K b f
    dsimp only
    omega
  · rintro _ ⟨f,rfl⟩
    have hw := index_rank K b f
    dsimp only
    have := index_le f
    omega

theorem index_max_rank :
    finrank K L - (⨆ f : Dual K L, (Matrix.of fun i j => f ⁅b i,b j⁆).rank) =
      index K L := by
  rw [iSup, (maximum_rank b).csSup_eq]
  have h := (index_le (0 : Dual K L)).trans (Submodule.finrank_le _)
  omega

end Kirillov
namespace Standard
variable (K : Type) [Field K] [CharZero K] (X : Family) (r : ℕ) (hr : X.startsAt ≤ r)
  (p : Pair r)
include hr

open Matrix in
theorem standard_flags (hx : X ≠ .A) (m : Mat K X r) :
    m ∈ standard K X r p ↔
      mᵀ * Fold.formM K X r + Fold.formM K X r * m = 0 ∧
      Fold.PreservesStandardFlag K X p.1 false m ∧ Fold.PreservesStandardFlag K X p.2 true m := by
  rw [standard_eq K X r hr]
  exact Fold.mem_iff_standard_flags K X hx hr p.swap m

theorem rank_formula {I : Type} [Fintype I] (b : Basis I K ↥(standard K X r p)) :
    finrank K ↥(standard K X r p) -
      (⨆ f : Dual K ↥(standard K X r p), (Matrix.of fun i j => f ⁅b i,b j⁆).rank) =
    (r - finrank K (X.spans K r p.1 ⊔ X.spans K r p.2 : Seaweed.Classical.RootSpan K r)) +
      finrank K (X.spans K r p.1 ⊓ X.spans K r p.2 : Seaweed.Classical.RootSpan K r) :=
  (Kirillov.index_max_rank b).trans (matrix_index K X r hr p)

theorem reflection_index :
    Kirillov.index K ↥(standard K X r p) =
      finrank ℚ (LinearMap.ker (Weyl.rootReflection (spans ℚ X r p.1) -
        Weyl.rootReflection (spans ℚ X r p.2))) :=
  (parabolic_index K X r hr p).trans (Family.reflection_defect X r p).symm

theorem count_frobenius :
    Nat.card {p : Pair r // ∃ f : Dual K ↥(standard K X r p), (Kirillov.form f).Nondegenerate} =
      Exec.total X r := by
  rw [← (canonical K).2.2 X |>.1]
  unfold distribution tally
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun p => by simp only [Kirillov.index_zero_iff,hr,true_and]

end Standard
end Seaweed
