import IndexOne.LieLower
import IndexOne.ReflectionProductDouble

/-!
# Realization of two Cartan reflections by an inner automorphism

In doubled coordinates the two families of root vectors need only satisfy
the bracket identities given below. The orthogonal frames supply the
normalizations of the two families. The exponential product is constructed
from those data.
-/

noncomputable section
namespace Seaweed.Transverse
open Module LieDeriv Weyl

variable {K H : Type} [RCLike K] [AddCommGroup H] [Module K H]
  {D X Y ι κ : Type*} [NormedLieRing D] [NormedLieSpace K D]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- Bracket data for opposite root vectors on each Cartan factor. -/
structure HasTriples (e : D ≃ₗ[K] Double H X Y)
    (u : ι → H) (α : ι → Dual K H) (v : κ → H) (β : κ → Dual K H) : Prop where
  left : ∀ i, ∃ x y : D, ⁅x,y⁆ = e.symm ((u i,0),0) ∧
    (∀ a b, ⁅e.symm ((a,b),0),x⁆ = α i a • x) ∧
    (∀ a b, ⁅e.symm ((a,b),0),y⁆ = -α i a • y)
  right : ∀ j, ∃ x y : D, ⁅x,y⁆ = e.symm ((0,v j),0) ∧
    (∀ a b, ⁅e.symm ((a,b),0),x⁆ = β j b • x) ∧
    (∀ a b, ⁅e.symm ((a,b),0),y⁆ = -β j b • y)

variable {P : H ≃ₗ[K] Dual K H} {U V : Submodule K H}
    {u : ι → H} {α : ι → Dual K H} {v : κ → H} {β : κ → Dual K H}

/-- Include both Cartan factors in the doubled algebra. -/
def cartanIn (e : D ≃ₗ[K] Double H X Y) : H × H →ₗ[K] D :=
  e.symm.toLinearMap.comp (LinearMap.inl K _ _)

theorem HasTriples.left_triple {e : D ≃ₗ[K] Double H X Y}
    (t : HasTriples e u α v β) (fu : Weyl.Frame P U u α) (i : ι) :
    ∃ w : Triple (cartanIn e), w.action =
      simple (u i,0) ((α i).comp (LinearMap.fst K H H)) := by
  obtain ⟨x,y,h,hx,hy⟩ := t.left i
  exact ⟨⟨x,y,(u i,0),(α i).comp (LinearMap.fst K H H),h,
    fun z => hx z.1 z.2,fun z => hy z.1 z.2,fu.norm i⟩,rfl⟩

theorem HasTriples.right_triple {e : D ≃ₗ[K] Double H X Y}
    (t : HasTriples e u α v β) (fv : Weyl.Frame P V v β) (j : κ) :
    ∃ w : Triple (cartanIn e), w.action =
      simple (0,v j) ((β j).comp (LinearMap.snd K H H)) := by
  obtain ⟨x,y,h,hx,hy⟩ := t.right j
  exact ⟨⟨x,y,(0,v j),(β j).comp (LinearMap.snd K H H),h,
    fun z => hx z.1 z.2,fun z => hy z.1 z.2,fv.norm j⟩,rfl⟩

/-- A single word realizing both reflections on their respective factors. -/
theorem realize_cartan [FiniteDimensional K D] [Fintype ι] [Fintype κ]
    (e : D ≃ₗ[K] Double H X Y) (fu : Weyl.Frame P U u α) (fv : Weyl.Frame P V v β)
    (hs : ∀ x y, P x y = P y x)
    (hU : IsCompl U (orth P U)) (hV : IsCompl V (orth P V))
    (t : HasTriples e u α v β) :
    ∃ xs : List D, ∀ a b, e (OnePoint.innerWord K xs (e.symm ((a,b),0))) =
      ((reflection P hU a,reflection P hV b),0) := by
  obtain ⟨xs,hxs⟩ := fu.realize_doubled fv hs hU hV (cartanIn e)
    (t.left_triple fu) (t.right_triple fv)
  refine ⟨xs,fun a b => ?_⟩
  exact (congrArg e (hxs (a,b))).trans (e.apply_symm_apply _)

end Seaweed.Transverse
end
