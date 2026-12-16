import IndexOne.TransverseScale

/-!
# A transverse lift in classical root coordinates

Transport the graph calculation along a coordinate equivalence. For the
two Cartan reflections the defect is the classical rank expression.
Realizing the exchange and the diagonal action as Lie automorphisms is a
separate step.
-/

noncomputable section
namespace Seaweed.Transverse
open Module LinearMap

section Transport
variable {K D E : Type*} [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup E] [Module K E] {Q a : Submodule K D} {g : Module.End K E} {δ : ℕ}

/-- Pull a transverse lift back along a linear coordinate change. -/
theorem Conclusion.of_coordinates (e : D ≃ₗ[K] E)
    (h : Conclusion (Q.map e.toLinearMap) (a.map e.toLinearMap) g δ) :
    Conclusion Q a (e.symm.conj g) δ := by
  have hi : Function.Injective e.toLinearMap := e.injective
  have hg : (Q.map (e.symm.conj g)).map e.toLinearMap = (Q.map e.toLinearMap).map g := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext x
    simp [LinearEquiv.conj_apply_apply]
  constructor
  · apply Submodule.map_injective_of_injective hi
    rw [Submodule.map_sup, Submodule.map_sup, hg, h.transverse, Submodule.map_top,
      range_eq_top.mpr (show Function.Surjective e.toLinearMap from e.surjective)]
  · apply (Submodule.map_le_map_iff_of_injective hi _ _).mp
    rw [Submodule.map_inf _ hi, hg]
    exact h.common_le
  · rw [← e.finrank_map_eq, Submodule.map_inf _ hi, hg]
    exact h.dimension

end Transport

open Seaweed.Classical Seaweed.Weyl

/-- One scaled lift with the full rank defect of the two cascade spans.
The coordinate assumptions specify only the two subspaces and the root
exchange maps. The scale is the square of a nonzero field element. -/
theorem exists_classical {K : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    {r : ℕ} {U V : RootSpan K r} (P : RootSpace K r ≃ₗ[K] Dual K (RootSpace K r))
    (hU : IsCompl U (orth P U)) (hV : IsCompl V (orth P V))
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : (ι → K) →ₗ[K] (κ → K)) (A : (ι → K) ≃ₗ[K] (κ → K))
    (B : (κ → K) →ₗ[K] (ι → K)) (dx : ι → ℕ) (dy : κ → ℕ)
    {D : Type*} [AddCommGroup D] [Module K D] {Q a : Submodule K D}
    (e : D ≃ₗ[K] Double (RootSpace K r) (ι → K) (κ → K))
    (hQ : Q.map e.toLinearMap = q (RootSpace K r) C)
    (ha : a.map e.toLinearMap = cartan K (RootSpace K r) (ι → K) (κ → K))
    (hx : ∀ i, 0 < dx i) :
    ∃ z : K, z ≠ 0 ∧ Conclusion Q a
      (e.symm.conj (diagonalAction (RootSpace K r) (fun i => (z^2) ^ dx i)
        (fun j => (z^2) ^ dy j)⁻¹ ∘ₗ exchange (reflection P hU) (reflection P hV) A.toLinearMap B))
      (rankIndex K U V) := by
  obtain ⟨z, hz, h⟩ := exists_scaled C A B dx dy (reflection P hU) (reflection P hV)
    (reflection_injective P hU) hx
  refine ⟨z, hz, Conclusion.of_coordinates e ?_⟩
  rw [hQ, ha, ← defect_classical P hU hV]
  exact h

end Seaweed.Transverse
