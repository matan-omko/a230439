import IndexOne.WeylDefect

/-!
# Transverse graphs in a doubled space

The ambient coordinates are a doubled Cartan space and two root spaces.
The embedded algebra uses the diagonal on the Cartan and the graph of C
on the roots. Its transform acts on the Cartan by s and t, exchanging
the root spaces by A and B. Eliminating the first root coordinate leaves
the linear equation with coefficient A − CBC.
-/

noncomputable section
namespace Seaweed.Transverse
open Module LinearMap

variable {K H X Y : Type*} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

abbrev Double (H X Y : Type*) := (H × H) × (X × Y)

/-- The diagonal and the graph. -/
def q (H : Type*) [AddCommGroup H] [Module K H] (C : X →ₗ[K] Y) :
    Submodule K (Double H X Y) where
  carrier := {z | z.1.1 = z.1.2 ∧ C z.2.1 = z.2.2}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨congrArg₂ (· + ·) ha hb, (map_add C _ _).trans (congrArg₂ (· + ·) ha' hb')⟩
  zero_mem' := ⟨rfl, map_zero C⟩
  smul_mem' := by
    rintro k a ⟨ha, ha'⟩
    exact ⟨congrArg (k • ·) ha, (map_smul C _ _).trans (congrArg (k • ·) ha')⟩

/-- Both Cartan directions independently. -/
def cartan (K H X Y : Type*) [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] :
    Submodule K (Double H X Y) := ker (LinearMap.snd K (H × H) (X × Y))

variable (s t : Module.End K H) (C A : X →ₗ[K] Y) (B : Y →ₗ[K] X)

def exchange : Module.End K (Double H X Y) where
  toFun z := ((s z.1.1, t z.1.2), B z.2.2, A z.2.1)
  map_add' := by intro x y; simp
  map_smul' := by intro k x; simp

def residual : X →ₗ[K] Y := A - C ∘ₗ B ∘ₗ C

@[simp] theorem residual_apply (v : X) : residual C A B v = A v - C (B (C v)) := rfl

/-- Back substitution gives the decomposition into the two graphs. -/
theorem split_roots (h : Function.Surjective (residual C A B)) (x : X) (y : Y) :
    ∃ u v : X, u + B (C v) = x ∧ C u + A v = y := by
  obtain ⟨v, hv⟩ := h (y - C x)
  refine ⟨x - B (C v), v, sub_add_cancel _ _, ?_⟩
  rw [map_sub, sub_add_eq_add_sub, add_sub_assoc, ← residual_apply, hv, add_sub_cancel]

/-- The three classes of directions used in the word induction. -/
theorem sup_eq_top (h : Function.Surjective (residual C A B)) :
    q H C ⊔ (q H C).map (exchange s t A B) ⊔ cartan K H X Y = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  rintro ⟨z, x, y⟩
  obtain ⟨u, v, hu, hv⟩ := split_roots C A B h x y
  refine Submodule.mem_sup.mpr ⟨((0, 0), x, y), ?_, (z, 0), mem_ker.mpr rfl, ?_⟩
  · refine Submodule.mem_sup.mpr ⟨((0, 0), u, C u), ⟨rfl, rfl⟩,
      exchange s t A B ((0, 0), v, C v), ⟨((0, 0), v, C v), ⟨rfl, rfl⟩, rfl⟩, ?_⟩
    simp [exchange, hu, hv]
  · simp

/-- Common Cartan vectors, parametrized by the kernel of the Weyl difference. -/
def common (X Y : Type*) [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] :
    ker (s - t) →ₗ[K] Double H X Y where
  toFun v := ((s v, t v), 0)
  map_add' := by intro v w; simp
  map_smul' := by intro k v; simp

theorem common_injective (hs : Function.Injective s) :
    Function.Injective (common s t X Y) := by
  intro u v huv
  exact Subtype.ext (hs (congrArg (fun z : Double H X Y => z.1.1) huv))

theorem common_le_inf :
    range (common s t X Y) ≤ q H C ⊓ (q H C).map (exchange s t A B) := by
  rintro _ ⟨u, rfl⟩
  have hu : s u = t u := sub_eq_zero.mp (mem_ker.mp u.property)
  refine ⟨⟨hu, map_zero C⟩, ⟨((u, u), 0), ⟨rfl, map_zero C⟩, ?_⟩⟩
  simp [exchange, common]

theorem inf_eq_range (h : Function.Injective (residual C A B)) :
    q H C ⊓ (q H C).map (exchange s t A B) = range (common s t X Y) := by
  apply le_antisymm _ (common_le_inf s t C A B)
  rintro _ ⟨hz, ⟨⟨⟨u, v⟩, x, y⟩, hw, rfl⟩⟩
  change u = v ∧ C x = y at hw
  obtain ⟨rfl, rfl⟩ := hw
  change s u = t u ∧ C (B (C x)) = A x at hz
  have hx : x = 0 := h (by rw [map_zero, residual_apply, hz.2, sub_self])
  refine ⟨⟨u, mem_ker.mpr (sub_eq_zero.mpr hz.1)⟩, ?_⟩
  simp [exchange, common, hx]

theorem defect_le [FiniteDimensional K H] [FiniteDimensional K X] [FiniteDimensional K Y]
    (hs : Function.Injective s) :
    finrank K (ker (s - t)) ≤ finrank K (q H C ⊓ (q H C).map (exchange s t A B) :
      Submodule K (Double H X Y)) := by
  rw [← finrank_range_of_inj (common_injective (X := X) (Y := Y) s t hs)]
  exact Submodule.finrank_mono (common_le_inf s t C A B)

theorem inf_dimension (hs : Function.Injective s) (h : Function.Injective (residual C A B)) :
    finrank K (q H C ⊓ (q H C).map (exchange s t A B) : Submodule K (Double H X Y)) =
      finrank K (ker (s - t)) := by
  rw [inf_eq_range s t C A B h, finrank_range_of_inj (common_injective s t hs)]

theorem inf_le_cartan (h : Function.Injective (residual C A B)) :
    q H C ⊓ (q H C).map (exchange s t A B) ≤ cartan K H X Y := by
  rw [inf_eq_range s t C A B h]
  rintro _ ⟨v, rfl⟩
  exact mem_ker.mpr rfl

/-- The two subspaces span all root directions. Their intersection lies in
the Cartan space and has the prescribed dimension. -/
structure Conclusion {D : Type*} [AddCommGroup D] [Module K D] (Q a : Submodule K D)
    (g : Module.End K D) (δ : ℕ) : Prop where
  transverse : Q ⊔ Q.map g ⊔ a = ⊤
  common_le : Q ⊓ Q.map g ≤ a
  dimension : finrank K (Q ⊓ Q.map g : Submodule K D) = δ

theorem conclusion (hs : Function.Injective s) (h : Function.Bijective (residual C A B)) :
    Conclusion (q H C) (cartan K H X Y) (exchange s t A B) (finrank K (ker (s - t))) :=
  ⟨sup_eq_top s t C A B h.2, inf_le_cartan s t C A B h.1, inf_dimension s t C A B hs h.1⟩

end Seaweed.Transverse

namespace Seaweed.Weyl
open Module LinearMap Transverse

variable {K H X Y : Type} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
variable (P : H ≃ₗ[K] Dual K H) {U V : Submodule K H} (hU : IsCompl U (orth P U))
  (hV : IsCompl V (orth P V))

theorem reflection_injective : Function.Injective (reflection P hU) := by
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro x hx
  change x - (2 : K) • proj P hU x = 0 at hx
  have he := sub_eq_zero.mp hx
  have hu : x ∈ U := he.symm ▸ U.smul_mem (2 : K) (proj_mem P hU x)
  have hp : proj P hU x = x := by
    simpa using proj_sum P hU hu (orth P U).zero_mem
  rw [hp, two_smul] at he
  exact (add_left_cancel (show x + x = x + 0 by rw [← he, add_zero]))

theorem reflection_conclusion [FiniteDimensional K H] [NeZero (2 : K)]
    (C A : X →ₗ[K] Y) (B : Y →ₗ[K] X) (h : Function.Bijective (residual C A B)) :
    Conclusion (q H C) (cartan K H X Y) (exchange (reflection P hU) (reflection P hV) A B)
      (finrank K H + finrank K U + finrank K V - 2 * finrank K (U ⊔ V : Submodule K H)) := by
  rw [← defect P hU hV]
  exact conclusion _ _ C A B (reflection_injective P hU) h

end Seaweed.Weyl
