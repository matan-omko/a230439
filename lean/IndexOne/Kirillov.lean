import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Lattice

/-!
# Lie algebra index and the Frobenius condition

The index is the least dimension of a coadjoint stabilizer. We use the
kernel of the alternating form attached to a functional, with no choice
of basis, cascade or family of subalgebras.
-/

noncomputable section
namespace Seaweed.Kirillov
open Module LinearMap

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The Kirillov form takes the value `f ⁅x, y⁆` at `(x, y)`. -/
def form (f : Dual K L) : LinearMap.BilinForm K L :=
  LinearMap.mk₂ K (fun x y : L => f ⁅x, y⁆)
    (fun _ _ _ => by simp only [add_lie, map_add])
    (fun _ _ _ => by simp only [smul_lie, map_smul])
    (fun _ _ _ => by simp only [lie_add, map_add])
    (fun _ _ _ => by simp only [lie_smul, map_smul])

@[simp] theorem form_apply (f : Dual K L) (x y : L) : form f x y = f ⁅x, y⁆ := rfl

theorem alternating (f : Dual K L) : (form f).IsAlt := by
  intro x
  rw [form_apply, lie_self, map_zero]

/-- The coadjoint stabilizer, viewed as a vector subspace. -/
def stabilizer (f : Dual K L) : Submodule K L := ker (form f)

theorem mem_stabilizer {f : Dual K L} {x : L} :
    x ∈ stabilizer f ↔ ∀ y : L, f ⁅x, y⁆ = 0 := by
  rw [stabilizer, mem_ker, LinearMap.ext_iff]
  rfl

/-- The minimum dimension among all coadjoint stabilizers. -/
def index (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] : ℕ :=
  sInf (Set.range fun f : Dual K L => finrank K (stabilizer f))

variable [FiniteDimensional K L]

theorem index_le (f : Dual K L) : index K L ≤ finrank K (stabilizer f) :=
  Nat.sInf_le ⟨f, rfl⟩

theorem index_attained (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] : ∃ f : Dual K L, finrank K (stabilizer f) = index K L :=
  Nat.sInf_mem (Set.range_nonempty _)

theorem index_zero_iff (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] :
    index K L = 0 ↔ ∃ f : Dual K L, (form f).Nondegenerate := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := index_attained K L
    exact ⟨f, BilinForm.nondegenerate_iff_ker_eq_bot.mpr
      (Submodule.finrank_eq_zero.mp (hf.trans h))⟩
  · rintro ⟨f, hf⟩
    exact Nat.eq_zero_of_le_zero ((index_le f).trans_eq
      (Submodule.finrank_eq_zero.mpr hf.ker_eq_bot))

end Seaweed.Kirillov
