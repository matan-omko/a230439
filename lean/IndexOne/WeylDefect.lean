import IndexOne.IncidenceRoots

/-!
# The defect of two subspace reflections

A single perfect pairing identifies the ambient space with its dual.
Each subspace splits off along its orthogonal complement. The kernel of
the difference of the two reflections is then a direct sum. Its dimension
is the rank expression used for the cascade spans.

The identification of the longest Weyl elements with these reflections
is a separate root-system assertion.
-/
namespace Seaweed.Weyl
open Module
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V ≃ₗ[K] Dual K V) {U W : Submodule K V}

def orth (U : Submodule K V) : Submodule K V :=
  U.dualAnnihilator.comap B.toLinearMap

theorem orth_sup (U W : Submodule K V) :
    orth B (U ⊔ W) = orth B U ⊓ orth B W := by
  rw [orth, Submodule.dualAnnihilator_sup_eq, Submodule.comap_inf]
  rfl

theorem dim_orth [FiniteDimensional K V] (U : Submodule K V) :
    finrank K U + finrank K (orth B U) = finrank K V := by
  have h := (B.symm.submoduleMap U.dualAnnihilator).finrank_eq
  rw [Submodule.map_equiv_eq_comap_symm] at h
  exact (congrArg (finrank K U + ·) h.symm).trans
    (Subspace.finrank_add_finrank_dualAnnihilator_eq U)

variable (hU : IsCompl U (orth B U)) (hW : IsCompl W (orth B W))

def proj : V →ₗ[K] V :=
  U.subtype.comp (U.linearProjOfIsCompl (orth B U) hU)

def reflection : V →ₗ[K] V :=
  LinearMap.id - (2 : K) • proj B hU

theorem proj_mem (x : V) : proj B hU x ∈ U :=
  (U.linearProjOfIsCompl (orth B U) hU x).property

theorem sub_proj_mem (x : V) : x - proj B hU x ∈ orth B U := by
  rw [← Submodule.linearProjOfIsCompl_apply_eq_zero_iff hU, map_sub]
  exact sub_eq_zero.mpr (Submodule.linearProjOfIsCompl_idempotent hU x).symm

theorem proj_sum {x y : V} (hx : x ∈ U) (hy : y ∈ orth B U) :
    proj B hU (x + y) = x := by
  rw [proj, LinearMap.comp_apply, map_add,
    Submodule.linearProjOfIsCompl_apply_right' hU y hy, add_zero]
  exact congrArg U.subtype (Submodule.linearProjOfIsCompl_apply_left hU ⟨x,hx⟩)

include hU in
theorem disjoint_parts : Disjoint (U ⊓ W) (orth B U ⊓ orth B W) :=
  hU.disjoint.mono inf_le_left inf_le_left

variable [NeZero (2 : K)]

theorem ker_eq :
    LinearMap.ker (reflection B hU - reflection B hW) =
      (U ⊓ W) ⊔ (orth B U ⊓ orth B W) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,reflection,reflection,
    LinearMap.sub_apply,LinearMap.sub_apply,sub_right_inj,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_right_inj (NeZero.ne (2 : K)),Submodule.mem_sup]
  constructor
  · intro h
    refine ⟨proj B hU x, ⟨proj_mem B hU x, ?_⟩, x - proj B hU x,
      ⟨sub_proj_mem B hU x, ?_⟩, add_sub_cancel _ _⟩
    · rw [h]
      exact proj_mem B hW x
    · rw [h]
      exact sub_proj_mem B hW x
  · rintro ⟨u, hu, y, hy, rfl⟩
    rw [proj_sum B hU hu.1 hy.1,proj_sum B hW hu.2 hy.2]

variable [FiniteDimensional K V]

theorem defect :
    finrank K (LinearMap.ker (reflection B hU - reflection B hW)) =
      finrank K V + finrank K U + finrank K W -
        2 * finrank K (U ⊔ W : Submodule K V) := by
  rw [ker_eq]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ W) (orth B U ⊓ orth B W)
  rw [Submodule.finrank_eq_zero.mpr (disjoint_iff.mp
    (disjoint_parts B hU (W := W))), Nat.add_zero] at h
  rw [h, ← orth_sup]
  have := dim_orth B (U ⊔ W)
  have := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

open Seaweed.Classical

theorem defect_classical {r : ℕ} (B : RootSpace K r ≃ₗ[K] Dual K (RootSpace K r))
    {U W : RootSpan K r} (hU : IsCompl U (orth B U)) (hW : IsCompl W (orth B W)) :
    finrank K (LinearMap.ker (reflection B hU - reflection B hW)) =
      rankIndex K U W := by
  rw [defect,Subspace.dual_finrank_eq,finrank_pi,Fintype.card_fin]
  have h := Submodule.finrank_le (U ⊔ W : RootSpan K r)
  rw [Subspace.dual_finrank_eq,finrank_pi,Fintype.card_fin] at h
  have := Submodule.finrank_sup_add_finrank_inf_eq U W
  simp only [rankIndex]
  omega

omit [NeZero (2 : K)]
/-- An anisotropic pairing makes the splitting hypothesis automatic. -/
theorem isCompl_of_anisotropic (ha : ∀ x, B x x = 0 → x = 0) (U : Submodule K V) :
    IsCompl U (orth B U) := by
  have hd : Disjoint U (orth B U) := by
    apply Submodule.disjoint_def.mpr
    intro x hx ho
    exact ha x ((Submodule.mem_dualAnnihilator (B x)).mp ho x hx)
  refine ⟨hd, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (orth B U)
  rw [Submodule.finrank_eq_zero.mpr (disjoint_iff.mp hd),Nat.add_zero,dim_orth] at h
  exact h

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [FiniteDimensional K V] in
theorem basis_anisotropic {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (x : V) (h : b.toDualEquiv x x = 0) : x = 0 := by
  have hs : ∑ i, b.repr x i * b.repr x i = 0 := by
    calc
      _ = b.toDual x (∑ i, b.repr x i • b i) := by
        simp only [map_sum,map_smul,Basis.toDual_apply_left,smul_eq_mul]
      _ = 0 := by rw [b.sum_repr]; exact h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (b.repr x i))).mp hs
  apply b.ext_elem
  intro i
  rw [map_zero,Finsupp.zero_apply]
  exact mul_self_eq_zero.mp (hz i (Finset.mem_univ i))

/-- Reflection in root coordinates using the ordinary dot product. -/
def rootReflection {r : ℕ} (U : RootSpan K r) : RootSpace K r →ₗ[K] RootSpace K r :=
  let b := (Pi.basisFun K (Fin r)).dualBasis
  reflection b.toDualEquiv (isCompl_of_anisotropic _ (basis_anisotropic b) U)

/-- Over an ordered field this holds for every pair of actual root spans. -/
theorem defect_roots {r : ℕ} (U W : RootSpan K r) :
    finrank K (LinearMap.ker (rootReflection U - rootReflection W)) = rankIndex K U W :=
  defect_classical _ _ _

end
end Seaweed.Weyl
