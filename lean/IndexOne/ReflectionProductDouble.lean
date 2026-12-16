import IndexOne.ReflectionProduct
import IndexOne.ReflectionLift

/-!
# Orthogonal products on the doubled Cartan

The two sets of reflections use disjoint coordinates and may have
different index types. Concatenating their lifts gives the two subspace
reflections on the embedded Cartan.
-/

namespace Seaweed.Weyl.Frame
open Module LieDeriv

variable {K H : Type} [AddCommGroup H] {ι κ : Type*}

section Algebra
variable [Field K] [Module K H]
    {P : H ≃ₗ[K] Dual K H} {U V : Submodule K H}
    {v : ι → H} {α : ι → Dual K H} {w : κ → H} {β : κ → Dual K H}

theorem product_first (l : List ι) (z : H × H) :
    (l.map fun i => simple (v i, 0) ((α i).comp (LinearMap.fst K H H))).prod z =
      ((l.map fun i => simple (v i) (α i)).prod z.1, z.2) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, End.mul_apply, ih]
    simp [End.mul_apply]

theorem product_second (m : List κ) (z : H × H) :
    (m.map fun j => simple (0, w j) ((β j).comp (LinearMap.snd K H H))).prod z =
      (z.1, (m.map fun j => simple (w j) (β j)).prod z.2) := by
  induction m with
  | nil => rfl
  | cons j m ih =>
    rw [List.map_cons, List.prod_cons, End.mul_apply, ih]
    simp [End.mul_apply]

variable (h : Frame P U v α) (g : Frame P V w β) (hs : ∀ x y, P x y = P y x)
    (hU : IsCompl U (orth P U)) (hV : IsCompl V (orth P V))

include h g hs

theorem doubled (l : List ι) (m : List κ) (hl : l.Nodup) (hall : ∀ j, j ∈ l)
    (hm : m.Nodup) (hball : ∀ j, j ∈ m) :
    (l.map (fun i => simple (v i, 0) ((α i).comp (LinearMap.fst K H H))) ++
      m.map (fun j => simple (0, w j) ((β j).comp (LinearMap.snd K H H)))).prod =
        LinearMap.prodMap (reflection P hU) (reflection P hV) := by
  apply LinearMap.ext
  intro z
  rw [List.prod_append, End.mul_apply, product_second, product_first,
    h.product hs hU l hl hall, g.product hs hV m hm hball]
  rfl

theorem doubled_univ [Fintype ι] [Fintype κ] :
    (Finset.univ.toList.map (fun i => simple (v i, 0) ((α i).comp (LinearMap.fst K H H))) ++
      Finset.univ.toList.map (fun j => simple (0, w j) ((β j).comp (LinearMap.snd K H H)))).prod =
        LinearMap.prodMap (reflection P hU) (reflection P hV) :=
  h.doubled g hs hU hV _ _ (Finset.nodup_toList _) (by simp) (Finset.nodup_toList _) (by simp)

end Algebra

variable {D : Type*} [RCLike K] [Module K H] [NormedLieRing D] [NormedLieSpace K D]
    [FiniteDimensional K D] {P : H ≃ₗ[K] Dual K H} {U V : Submodule K H}
    {v : ι → H} {α : ι → Dual K H} {w : κ → H} {β : κ → Dual K H}

theorem realize_doubled (h : Frame P U v α) (g : Frame P V w β)
    (hs : ∀ x y, P x y = P y x) (hU : IsCompl U (orth P U)) (hV : IsCompl V (orth P V))
    [Fintype ι] [Fintype κ] (J : H × H →ₗ[K] D)
    (hl : ∀ i, ∃ t : Triple J, t.action = simple (v i, 0) ((α i).comp (LinearMap.fst K H H)))
    (hr : ∀ j, ∃ t : Triple J, t.action = simple (0, w j) ((β j).comp (LinearMap.snd K H H))) :
    ∃ xs : List D, ∀ z : H × H, (xs.map fun x => expEnd (adj K D x)).prod (J z) =
      J (reflection P hU z.1, reflection P hV z.2) := by
  obtain ⟨xs, hx⟩ := Triple.realize_factors (J := J)
    (fun i => simple (v i, 0) ((α i).comp (LinearMap.fst K H H)))
    Finset.univ.toList (fun i _ => hl i)
  obtain ⟨ys, hy⟩ := Triple.realize_factors (J := J)
    (fun j => simple (0, w j) ((β j).comp (LinearMap.snd K H H)))
    Finset.univ.toList (fun j _ => hr j)
  refine ⟨xs ++ ys, fun z => ?_⟩
  rw [List.map_append, List.prod_append, End.mul_apply, hy, hx, ← End.mul_apply,
    ← List.prod_append, h.doubled_univ g hs hU hV]
  rfl

end Seaweed.Weyl.Frame
