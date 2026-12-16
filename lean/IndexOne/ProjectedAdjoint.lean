import IndexOne.Kirillov

/-!
# Projected adjoints of a Lagrangian Lie subalgebra

For an isotropic Lie embedding into a quadratic algebra of twice the
dimension, pairing identifies the quotient with the dual. Under this
identification the projected adjoints are exactly the Kirillov forms.
All hypotheses refer to the embedding and the ambient bilinear form.
Even symmetry of the latter is unnecessary for the kernel calculation.
-/

noncomputable section
namespace Seaweed.Kirillov
open Module LinearMap

variable {K L D : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieRing D] [LieAlgebra K D]

/-- Restrict an ambient functional given by the bilinear form. -/
def pairing (i : L →ₗ⁅K⁆ D) (B : LinearMap.BilinForm K D) : D →ₗ[K] Dual K L :=
  i.toLinearMap.dualMap.comp B

@[simp] theorem pairing_apply (i : L →ₗ⁅K⁆ D) (B : LinearMap.BilinForm K D) (x : D) (y : L) :
    pairing i B x y = B x (i y) := rfl

/-- Restrict the adjoint action to the embedded algebra, then pass to the quotient. -/
def projectedAdjoint (i : L →ₗ⁅K⁆ D) (x : D) : L →ₗ[K] D ⧸ range i.toLinearMap :=
  (range i.toLinearMap).mkQ.comp
    ({ toFun := fun u => ⁅x, i u⁆
       map_add' := fun u v => by rw [i.map_add, lie_add]
       map_smul' := fun c u => by rw [i.map_smul, lie_smul]; rfl } : L →ₗ[K] D)

theorem mem_ker_projectedAdjoint {i : L →ₗ⁅K⁆ D} {x : D} {u : L} :
    u ∈ ker (projectedAdjoint i x) ↔ ⁅x, i u⁆ ∈ range i.toLinearMap :=
  Submodule.Quotient.mk_eq_zero (range i.toLinearMap)

variable [FiniteDimensional K D]

/-- The hypotheses for the doubled-algebra argument. -/
structure Lagrangian (i : L →ₗ⁅K⁆ D) (B : LinearMap.BilinForm K D) : Prop where
  injective : Function.Injective i
  nondegenerate : B.Nondegenerate
  invariant : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆
  isotropic : ∀ u v, B (i u) (i v) = 0
  dimension : finrank K D = 2 * finrank K L

namespace Lagrangian
variable {i : L →ₗ⁅K⁆ D} {B : LinearMap.BilinForm K D} (h : Lagrangian i B)

include h in
theorem pairing_surjective : Function.Surjective (pairing i B) :=
  (dualMap_surjective_iff.mpr (show Function.Injective i.toLinearMap from h.injective)).comp
    (B.toDual h.nondegenerate).surjective

include h in
theorem range_eq_ker : range i.toLinearMap = ker (pairing i B) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨u, rfl⟩
    exact mem_ker.mpr (LinearMap.ext fun v => h.isotropic u v)
  · have hd := (pairing i B).finrank_range_add_finrank_ker
    rw [range_eq_top.mpr h.pairing_surjective, finrank_top, Subspace.dual_finrank_eq,
      h.dimension, two_mul] at hd
    rw [finrank_range_of_inj (show Function.Injective i.toLinearMap from h.injective)]
    exact (Nat.add_left_cancel hd).symm

/-- The canonical quotient identification induced by the ambient form. -/
def quotientDual (h : Lagrangian i B) : (D ⧸ range i.toLinearMap) ≃ₗ[K] Dual K L :=
  (Submodule.quotEquivOfEq _ _ h.range_eq_ker).trans
    ((pairing i B).quotKerEquivOfSurjective h.pairing_surjective)

@[simp] theorem quotientDual_mk (x : D) :
    h.quotientDual ((range i.toLinearMap).mkQ x) = pairing i B x := rfl

theorem form_eq_projectedAdjoint (x : D) :
    form (pairing i B x) = h.quotientDual.toLinearMap.comp (projectedAdjoint i x) := by
  ext u v
  change B x (i ⁅u, v⁆) = B ⁅x, i u⁆ (i v)
  rw [i.map_lie, h.invariant]

include h in
theorem stabilizer_eq_ker (x : D) :
    stabilizer (pairing i B x) = ker (projectedAdjoint i x) := by
  rw [stabilizer, h.form_eq_projectedAdjoint, ker_comp_of_ker_eq_bot _ h.quotientDual.ker]

variable [FiniteDimensional K L]

include h in
theorem index_eq : index K L =
    sInf (Set.range fun x : D => finrank K (ker (projectedAdjoint i x))) := by
  unfold index
  rw [← h.pairing_surjective.range_comp (fun f => finrank K (stabilizer f))]
  apply congrArg sInf
  apply congrArg Set.range
  funext x
  exact congrArg (fun W : Submodule K L => finrank K W) (h.stabilizer_eq_ker x)

include h in
theorem index_zero_iff_bijective :
    index K L = 0 ↔ ∃ x : D, Function.Bijective (projectedAdjoint i x) := by
  rw [index_zero_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨x, rfl⟩ := h.pairing_surjective f
    have hi := ker_eq_bot.mp ((h.stabilizer_eq_ker x).symm.trans hf.ker_eq_bot)
    have hd : finrank K L = finrank K (D ⧸ range i.toLinearMap) :=
      (h.quotientDual.finrank_eq.trans Subspace.dual_finrank_eq).symm
    exact ⟨x, hi, (injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  · rintro ⟨x, hi, _⟩
    exact ⟨pairing i B x, BilinForm.nondegenerate_iff_ker_eq_bot.mpr
      ((h.stabilizer_eq_ker x).trans (ker_eq_bot.mpr hi))⟩

end Lagrangian
end Seaweed.Kirillov
