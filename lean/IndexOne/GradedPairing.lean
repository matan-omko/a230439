import IndexOne.GradedOrthogonal

/-! # Recovering the opposite root pairing from an invariant trace form -/
noncomputable section
namespace Seaweed.DoubleForm
open Module LinearMap Transverse
variable {K D L H I : Type} [Field K] [LieRing D] [LieAlgebra K D]
    [LieRing L] [LieAlgebra K L] [AddCommGroup H] [Module K H] [Fintype I]

variable [CharZero K]

set_option maxHeartbeats 1000000 in
theorem exists_cross (i : L →ₗ⁅K⁆ D) (B : LinearMap.BilinForm K D)
    (lag : Kirillov.Lagrangian i B) (bsym : ∀ x y, B x y = B y x)
    (e : D ≃ₗ[K] Double H (I → K) (I → K))
    (C : (I → K) →ₗ[K] (I → K))
    (hQ : (range i.toLinearMap).map e.toLinearMap = q H C)
    (P : H ≃ₗ[K] Dual K H) (s : K) (hs : s ≠ 0)
    (hP : ∀ x y : H × H, B (e.symm (x,0)) (e.symm (y,0)) = s * (P x.1 y.1 - P x.2 y.2))
    (h : D) (d : I → ℕ) (pos : ∀ j, 0 < d j)
    (grades : ∀ x : D, e ⁅h,x⁆ =
      (0,(fun j => (d j : K) * (e x).2.1 j),fun j => -(d j : K) * (e x).2.2 j)) :
    ∃ R : (I → K) ≃ₗ[K] Dual K (I → K), (∀ x y, R x (C y) + R y (C x) = 0) ∧
      (∀ x y z, form P R e ⁅x,y⁆ z = form P R e x ⁅y,z⁆) := by
  classical
  obtain ⟨ho,hx,hy⟩ := graded_zero B lag.invariant e h d pos grades
  let U : (I → K) →ₗ[K] D :=
    { toFun := fun u => e.symm (0,u,0)
      map_add' := fun u v => by rw [← map_add]; simp
      map_smul' := fun a u => by simp [← map_smul] }
  let V : (I → K) →ₗ[K] D :=
    { toFun := fun u => e.symm (0,0,u)
      map_add' := fun u v => by rw [← map_add]; simp
      map_smul' := fun a u => by simp [← map_smul] }
  let T : LinearMap.BilinForm K (I → K) :=
    LinearMap.mk₂ K (fun u v => s⁻¹ * B (U u) (V v))
      (by intros; simp [mul_add]) (by intros; simp; ring)
      (by intros; simp [mul_add]) (by intros; simp; ring)
  have parts (x : D) :
      x = e.symm ((e x).1,0) + e.symm (0,(e x).2.1,0) + e.symm (0,0,(e x).2.2) := by
    rw [← map_add,← map_add]
    simp
  have oh (u v : I → K) (x : H × H) :
      B (e.symm (0,u,v)) (e.symm (x,0)) = 0 := (bsym _ _).trans (ho x u v)
  have nd : T.Nondegenerate := by
    intro u hu
    have z : e.symm (0,u,0) = 0 := by
      apply lag.nondegenerate
      intro y
      have t := hu (e y).2.2
      change s⁻¹ * B (e.symm (0,u,0)) (e.symm (0,0,(e y).2.2)) = 0 at t
      rw [parts y,map_add,map_add,oh,hx,(mul_eq_zero.mp t).resolve_left (inv_ne_zero hs)]
      simp
    have t := congrArg e z
    simp only [LinearEquiv.apply_symm_apply,map_zero] at t
    exact congrArg (fun w => w.2.1) t
  let R := T.toDual nd
  have uv (u v : I → K) :
      B (e.symm (0,u,0)) (e.symm (0,0,v)) = s * (R u v) :=
    (mul_inv_cancel_left₀ hs _).symm
  have vu (v u : I → K) :
      B (e.symm (0,0,v)) (e.symm (0,u,0)) = s * (R u v) := (bsym _ _).trans (uv u v)
  have heq (x y : D) : B x y = s * form P R e x y := by
    conv_lhs => rw [parts x,parts y]
    simp only [map_add,LinearMap.add_apply,hP,ho,oh,hx,hy,uv,vu,form_apply,value]
    ring
  refine ⟨R,?_,?_⟩
  · have lift (u : I → K) : ∃ x, e (i x) = (0,u,C u) := by
      have hm : (0,u,C u) ∈ (range i.toLinearMap).map e.toLinearMap := by
        rw [hQ]
        exact ⟨rfl,rfl⟩
      obtain ⟨_,⟨x,rfl⟩,he⟩ := hm
      exact ⟨x,he⟩
    intro u v
    obtain ⟨x,ex⟩ := lift u
    obtain ⟨y,ey⟩ := lift v
    have z := lag.isotropic x y
    rw [heq] at z
    simpa [form_apply,value,ex,ey] using (mul_eq_zero.mp z).resolve_left hs
  · intro x y z
    apply mul_left_cancel₀ hs
    rw [← heq,← heq,lag.invariant]

end Seaweed.DoubleForm
