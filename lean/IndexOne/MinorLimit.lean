import IndexOne.MinorLimitRank
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix

/-!
# From vanishing minors along curves to an index lower bound

Only scalar derivatives of matrix coefficients at zero are needed.
For a curve of matrices through zero, divide each entry by the parameter.
Continuity of the determinant then transfers its vanishing to the tangent
matrix. The projected curve starts at zero because we divide out by
the image of the embedding.
-/

namespace Seaweed.Kirillov
open Module LinearMap Filter Topology

variable {K : Type*} [NontriviallyNormedField K]

namespace MinorLimit

/-- No smoothness or analyticity is required away from zero. -/
theorem det_tangent {k : ℕ} {A : K → Matrix (Fin k) (Fin k) K}
    {B : Matrix (Fin k) (Fin k) K} (h₀ : A 0 = 0)
    (hd : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0)
    (hv : ∀ᶠ t in 𝓝[≠] (0 : K), (A t).det = 0) :
    B.det = 0 := by
  have ht : Tendsto (fun t => t⁻¹ • A t) (𝓝[≠] (0 : K)) (𝓝 B) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [zero_add, h₀, Matrix.zero_apply, sub_zero, Matrix.smul_apply]
      using (hd i j).tendsto_slope_zero
  have hc : Continuous (Matrix.det : Matrix (Fin k) (Fin k) K → K) :=
    continuous_id.matrix_det
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hv] with t ht
  simp only [Function.comp_apply, Matrix.det_smul, ht, mul_zero]

variable {L D : Type*} [LieRing L] [LieAlgebra K L] [LieRing D] [LieAlgebra K D]
    (i : L →ₗ⁅K⁆ D) (x : D) {Z : K → End K D} {k : ℕ}

theorem test_projectedAdjoint (h₀ : Z 0 = 1)
    (hd : ∀ d : D, ∀ φ : Dual K D, HasDerivAt (fun t => φ (Z t d)) (φ ⁅x, d⁆) 0)
    (hv : ∀ᶠ t in 𝓝[≠] (0 : K),
      Test ((range i.toLinearMap).mkQ.comp ((Z t).comp i.toLinearMap)) k) :
    Test (projectedAdjoint i x) k := by
  intro u v
  let π := (range i.toLinearMap).mkQ
  apply det_tangent (A := fun t => Matrix.of fun a b => v a (π (Z t (i (u b)))))
  · ext a b
    have hz : π (i (u b)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨u b, rfl⟩
    simp only [Matrix.of_apply, h₀, End.one_apply, hz, map_zero, Matrix.zero_apply]
  · exact fun a b => hd (i (u b)) ((v a).comp π)
  · exact hv.mono fun _ h => h u v

end MinorLimit

namespace Lagrangian
open MinorLimit

variable {L D : Type*} [LieRing L] [LieAlgebra K L] [LieRing D] [LieAlgebra K D]
    [FiniteDimensional K L] [FiniteDimensional K D] {i : L →ₗ⁅K⁆ D}
    {B : LinearMap.BilinForm K D} (h : Lagrangian i B)

include h in
theorem index_ge_of_minors {δ : ℕ} (hδ : δ ≤ finrank K L)
    (hv : ∀ x : D, ∃ Z : K → End K D, Z 0 = 1 ∧
      (∀ d : D, ∀ φ : Dual K D, HasDerivAt (fun t => φ (Z t d)) (φ ⁅x, d⁆) 0) ∧
      ∀ t, Test ((range i.toLinearMap).mkQ.comp ((Z t).comp i.toLinearMap))
        (finrank K L - δ + 1)) :
    δ ≤ index K L := by
  rw [h.index_eq]
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  change δ ≤ finrank K (ker (projectedAdjoint i x))
  obtain ⟨Z, h₀, hd, ht⟩ := hv x
  exact (test_iff_ker _ hδ).mp (test_projectedAdjoint i x h₀ hd (Eventually.of_forall ht))

end Lagrangian
end Seaweed.Kirillov
