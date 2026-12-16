import IndexOne.LieIndexTheorem

/-! # Orthogonality of weights for invariant bilinear forms

The zero weight is orthogonal to every nonzero weight. Both the strictly
positive part and the strictly negative part are totally isotropic.
-/
namespace Seaweed.DoubleForm
variable {K D H I : Type} [Field K] [LieRing D] [LieAlgebra K D]
    [AddCommGroup H] [Module K H] [Fintype I]

theorem weight_zero (B : LinearMap.BilinForm K D)
    (inv : ∀ x y z, B ⁅x,y⁆ z = B x ⁅y,z⁆)
    {h x y : D} {a b : K} (hx : ⁅h,x⁆ = a • x) (hy : ⁅h,y⁆ = b • y)
    (hne : a + b ≠ 0) : B x y = 0 := by
  have he := inv x h y
  rw [← lie_skew x h,hx,hy,map_neg,map_smul,LinearMap.neg_apply,LinearMap.smul_apply,
    map_smul,smul_eq_mul,smul_eq_mul] at he
  apply (mul_eq_zero.mp (show (a+b) * B x y = 0 from ?_)).resolve_left hne
  rw [add_mul,← he,add_neg_cancel]

variable [CharZero K]

theorem graded_zero (B : LinearMap.BilinForm K D)
    (inv : ∀ x y z, B ⁅x,y⁆ z = B x ⁅y,z⁆)
    (e : D ≃ₗ[K] Transverse.Double H (I → K) (I → K)) (h : D)
    (d : I → ℕ) (pos : ∀ i, 0 < d i)
    (grades : ∀ x : D, e ⁅h,x⁆ =
      (0,(fun j => (d j : K) * (e x).2.1 j),fun j => -(d j : K) * (e x).2.2 j)) :
    (∀ (x : H × H) (u v : I → K), B (e.symm (x,0)) (e.symm (0,u,v)) = 0) ∧
    (∀ u v : I → K, B (e.symm (0,u,0)) (e.symm (0,v,0)) = 0) ∧
    (∀ u v : I → K, B (e.symm (0,0,u)) (e.symm (0,0,v)) = 0) := by
  classical
  let P := fun i => e.symm (0,Pi.basisFun K I i,0)
  let N := fun i => e.symm (0,0,Pi.basisFun K I i)
  have z (x : H × H) : ⁅h,e.symm (x,0)⁆ = (0 : K) • e.symm (x,0) := by
    apply e.injective
    rw [grades]
    simp
    rfl
  have p (i : I) : ⁅h,P i⁆ = (d i : K) • P i := by
    apply e.injective
    rw [grades,map_smul]
    simp only [P,LinearEquiv.apply_symm_apply]
    refine Prod.ext (by simp) (Prod.ext ?_ (by ext j; simp))
    funext j
    by_cases hji : j = i <;> simp [Pi.basisFun_apply,Pi.single_apply,hji]
  have n (i : I) : ⁅h,N i⁆ = -(d i : K) • N i := by
    apply e.injective
    rw [grades,map_smul]
    simp only [N,LinearEquiv.apply_symm_apply]
    refine Prod.ext (by simp) (Prod.ext (by ext j; simp) ?_)
    funext j
    by_cases hji : j = i <;> simp [Pi.basisFun_apply,Pi.single_apply,hji]
  have ep (u : I → K) : e.symm (0,u,0) = ∑ i, u i • P i := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply,map_sum]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [P,Prod.fst_sum,Prod.snd_sum]
    ext j
    simp [Finset.sum_apply,Pi.basisFun_apply,Pi.single_apply]
  have en (u : I → K) : e.symm (0,0,u) = ∑ i, u i • N i := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply,map_sum]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [N,Prod.fst_sum,Prod.snd_sum]
    ext j
    simp [Finset.sum_apply,Pi.basisFun_apply,Pi.single_apply]
  have hd (i : I) : (d i : K) ≠ 0 := Nat.cast_ne_zero.mpr (pos i).ne'
  have hs (i j : I) : (d i : K) + (d j : K) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (add_pos (pos i) (pos j)).ne'
  refine ⟨?_,?_,?_⟩
  · intro x u v
    have zp (i : I) := weight_zero B inv (z x) (p i) (by simpa using hd i)
    have zn (i : I) := weight_zero B inv (z x) (n i) (by simpa using hd i)
    have es : e.symm (0,u,v) = e.symm (0,u,0) + e.symm (0,0,v) := by
      rw [← map_add]
      simp
    rw [es,ep,en]
    simp [map_sum,zp,zn]
  · intro u v
    have pp (i j : I) := weight_zero B inv (p i) (p j) (hs i j)
    rw [ep,ep]
    simp [map_sum,LinearMap.sum_apply,LinearMap.smul_apply,pp]
  · intro u v
    have nn (i j : I) := weight_zero B inv (n i) (n j) (by
      rw [← neg_add]
      exact neg_ne_zero.mpr (hs i j))
    rw [en,en]
    simp [map_sum,LinearMap.sum_apply,LinearMap.smul_apply,nn]

end Seaweed.DoubleForm
