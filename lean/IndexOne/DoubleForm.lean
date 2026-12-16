import IndexOne.Transverse
import IndexOne.ProjectedAdjoint

/-!
# The invariant pairing on a doubled Levi algebra

Two Cartan terms with opposite signs cancel on the diagonal. The remaining
two terms pair opposite root spaces. On the graph of C their cancellation
is exactly skewness of C for the cross-pairing. An invariant form with
these coordinates therefore gives a Lagrangian embedding.
-/

noncomputable section
namespace Seaweed.DoubleForm
open Module LinearMap Transverse

variable {K H X Y : Type*} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
variable (P : H ≃ₗ[K] Dual K H) (R : X ≃ₗ[K] Dual K Y)

def value (x y : Double H X Y) : K :=
  P x.1.1 y.1.1 - P x.1.2 y.1.2 + R x.2.1 y.2.2 + R y.2.1 x.2.2

section Linear
variable {D : Type*} [AddCommGroup D] [Module K D] (e : D ≃ₗ[K] Double H X Y)

/-- The doubled form in coordinates, using two perfect pairings. -/
def form : LinearMap.BilinForm K D :=
  LinearMap.mk₂ K (fun x y => value P R (e x) (e y))
    (fun _ _ _ => by simp [value]; abel)
    (fun _ _ _ => by simp [value, mul_sub, mul_add])
    (fun _ _ _ => by simp [value]; abel)
    (fun _ _ _ => by simp [value, mul_sub, mul_add])

@[simp] theorem form_apply (u v : D) : form P R e u v = value P R (e u) (e v) := rfl

theorem symmetric (hp : ∀ x y, P x y = P y x) : (form P R e).IsSymm := by
  intro u v
  change value P R (e u) (e v) = value P R (e v) (e u)
  unfold value
  rw [hp (e u).1.1, hp (e u).1.2, add_right_comm]

theorem nondegenerate : (form P R e).Nondegenerate := by
  intro u hu
  have hv (v : Double H X Y) : value P R (e u) v = 0 := by
    simpa using hu (e.symm v)
  apply e.injective
  rw [map_zero]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · apply P.injective
    ext h
    simpa [value] using hv ((h, 0), 0)
  · apply P.injective
    ext h
    simpa [value] using hv ((0, h), 0)
  · apply R.injective
    ext y
    simpa [value] using hv (0, 0, y)
  · change (e u).2.2 = 0
    apply (forall_dual_apply_eq_zero_iff K _).mp
    intro f
    obtain ⟨x, rfl⟩ := R.surjective f
    simpa [value] using hv (0, x, 0)

variable (C : X →ₗ[K] Y)

/-- Parametrization of the diagonal and graph by one Cartan and one root vector. -/
def graph (H : Type*) [AddCommGroup H] [Module K H] (C : X →ₗ[K] Y) :
    (H × X) →ₗ[K] Double H X Y where
  toFun z := ((z.1, z.1), z.2, C z.2)
  map_add' := by intro x y; simp
  map_smul' := by intro k x; simp

theorem graph_range (H : Type*) [AddCommGroup H] [Module K H] :
    range (graph H C) = q H C := by
  ext ⟨⟨a, b⟩, x, y⟩
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hb, hy⟩
    change a = b at hb
    change C x = y at hy
    exact ⟨(a, x), by simp [graph, hb, hy]⟩

theorem graph_dimension (H : Type*) [AddCommGroup H] [Module K H] :
    finrank K (q H C) = finrank K (H × X) := by
  rw [← graph_range]
  apply finrank_range_of_inj
  intro x y h
  exact congrArg (fun z : Double H X Y => (z.1.1, z.2.1)) h

theorem value_on_graph (hC : ∀ x y, R x (C y) + R y (C x) = 0)
    {u v : Double H X Y} (hu : u ∈ q H C) (hv : v ∈ q H C) : value P R u v = 0 := by
  rw [← graph_range] at hu hv
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y, rfl⟩ := hv
  simp [graph, value, hC]

end Linear

section Invariance
variable {D : Type*} [LieRing D] [LieAlgebra K D] (B : LinearMap.BilinForm K D)

/-- An equality with a given matrix pairing can be checked on a spanning set. -/
theorem eq_of_span {B' : LinearMap.BilinForm K D} {S : Set D} (hS : Submodule.span K S = ⊤)
    (h : ∀ u ∈ S, ∀ v ∈ S, B u v = B' u v) : B = B' := by
  apply LinearMap.ext_on hS
  intro u hu
  exact LinearMap.ext_on hS (fun v hv => h u hu v hv)

/-- The invariance identity is trilinear. -/
theorem invariant_of_span {S : Set D} (hS : Submodule.span K S = ⊤)
    (h : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, B ⁅u, v⁆ w = B u ⁅v, w⁆) :
    ∀ u v w, B ⁅u, v⁆ w = B u ⁅v, w⁆ := by
  have hall (x : D) : x ∈ Submodule.span K S := hS.symm ▸ Submodule.mem_top
  intro u v w
  induction hall u using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [add_lie, h₁, h₂]
  | smul _ _ _ h₁ => simp [smul_lie, h₁]
  | mem u hu =>
    induction hall v using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [lie_add, add_lie, h₁, h₂]
    | smul _ _ _ h₁ => simp [lie_smul, smul_lie, h₁]
    | mem v hv =>
      induction hall w using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ h₁ h₂ => simp [lie_add, h₁, h₂]
      | smul _ _ _ h₁ => simp [lie_smul, h₁]
      | mem w hw => exact h u hu v hv w hw

end Invariance

variable {L D : Type*} [LieRing L] [LieAlgebra K L] [LieRing D] [LieAlgebra K D]
  (e : D ≃ₗ[K] Double H X Y) (C : X →ₗ[K] Y) (i : L →ₗ⁅K⁆ D)

theorem isotropic (hq : (range i.toLinearMap).map e.toLinearMap = q H C)
    (hC : ∀ x y, R x (C y) + R y (C x) = 0) (u v : L) :
    form P R e (i u) (i v) = 0 := by
  have hm (w : L) : e (i w) ∈ q H C := by
    rw [← hq]
    exact ⟨i w, ⟨w, rfl⟩, rfl⟩
  exact value_on_graph P R C hC (hm u) (hm v)

variable [FiniteDimensional K D]

include R in
theorem double_dimension (hi : Function.Injective i)
    (hq : (range i.toLinearMap).map e.toLinearMap = q H C) :
    finrank K D = 2 * finrank K L := by
  haveI : FiniteDimensional K (Double H X Y) :=
    FiniteDimensional.of_surjective e.toLinearMap e.surjective
  haveI : FiniteDimensional K (H × H) :=
    FiniteDimensional.of_surjective (LinearMap.fst K (H × H) (X × Y)) fst_surjective
  haveI : FiniteDimensional K (X × Y) :=
    FiniteDimensional.of_surjective (LinearMap.snd K (H × H) (X × Y)) snd_surjective
  haveI : FiniteDimensional K H :=
    FiniteDimensional.of_surjective (LinearMap.fst K H H) fst_surjective
  haveI : FiniteDimensional K X :=
    FiniteDimensional.of_surjective (LinearMap.fst K X Y) fst_surjective
  haveI : FiniteDimensional K Y :=
    FiniteDimensional.of_surjective (LinearMap.snd K X Y) snd_surjective
  have hd : finrank K L = finrank K (H × X) := by
    rw [← graph_dimension C, ← hq, e.finrank_map_eq]
    exact (finrank_range_of_inj (show Function.Injective i.toLinearMap from hi)).symm
  rw [e.finrank_eq, hd]
  unfold Double
  simp only [finrank_prod, ← R.finrank_eq.trans Subspace.dual_finrank_eq]
  omega

/-- The embedding is Lagrangian once the ambient pairing is invariant. -/
theorem lagrangian (hi : Function.Injective i)
    (hq : (range i.toLinearMap).map e.toLinearMap = q H C)
    (hC : ∀ x y, R x (C y) + R y (C x) = 0)
    (hInv : ∀ u v w, form P R e ⁅u, v⁆ w = form P R e u ⁅v, w⁆) :
    Kirillov.Lagrangian i (form P R e) :=
  ⟨hi, nondegenerate P R e, hInv, isotropic P R e C i hq hC, double_dimension R e C i hi hq⟩

/-- For a supplied ambient form it suffices to check the matrix entries
and the invariance identity on a spanning set. -/
theorem lagrangian_of_span (B : LinearMap.BilinForm K D)
    (hi : Function.Injective i) (hq : (range i.toLinearMap).map e.toLinearMap = q H C)
    (hC : ∀ x y, R x (C y) + R y (C x) = 0) {S : Set D} (hS : Submodule.span K S = ⊤)
    (hB : ∀ u ∈ S, ∀ v ∈ S, B u v = value P R (e u) (e v))
    (hInv : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, B ⁅u, v⁆ w = B u ⁅v, w⁆) :
    Kirillov.Lagrangian i B := by
  have he : B = form P R e := eq_of_span B hS hB
  subst B
  exact lagrangian P R e C i hi hq hC (invariant_of_span _ hS hInv)

end Seaweed.DoubleForm
