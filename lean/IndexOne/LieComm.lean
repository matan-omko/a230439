import IndexOne.LieDeriv
import Mathlib.Algebra.Lie.Basic

/-!
# Commutation laws for infinitesimal left and right multiplication

The sign in the left commutator is negative because differentiation acts
on functions by pullback. For the adjoint action the swap at a given
evaluation only requires a Lie homomorphism, without invertibility.
-/
namespace Seaweed.LieDeriv
open Module
noncomputable section

section Actions
variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D]

private theorem comm_of_var (U V W : Derivation K (poly K D) (poly K D))
    (h : ∀ ℓ, U (V (var ℓ)) = V (U (var ℓ)) - W (var ℓ)) (f : poly K D) :
    U (V f) = V (U f) - W f := by
  induction f using poly_induction with
  | lin ℓ => exact h ℓ
  | c k => simp
  | add f g hf hg =>
    simp only [map_add,hf,hg]
    ring
  | mul f g hf hg =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,hf,hg]
    ring

variable [Infinite K] (ρ : D →ₗ[K] End K D)

/-- Negative commutator for left differentiation. -/
theorem commLL (bracket : D → D → D)
    (h : ∀ x y, ρ (bracket x y) = ρ x * ρ y - ρ y * ρ x) (x y : D) (f : poly K D) :
    Llin ρ x (Llin ρ y f) = Llin ρ y (Llin ρ x f) - Llin ρ (bracket x y) f := by
  refine comm_of_var (L ρ x) (L ρ y) (L ρ (bracket x y)) ?_ f
  intro ℓ
  simp only [L_var]
  apply poly_ext
  intro Z
  simp only [map_sub,ev_var,LinearMap.comp_apply,LinearMap.mulLeft_apply]
  rw [h,sub_mul,map_sub,mul_assoc,mul_assoc,sub_sub_cancel]

/-- The right action commutes with the left one. -/
theorem commRL (x y : D) (f : poly K D) :
    Rlin ρ x (Llin ρ y f) = Llin ρ y (Rlin ρ x f) := by
  suffices R ρ x (L ρ y f) = L ρ y (R ρ x f) - (0 : Derivation K (poly K D) (poly K D)) f by
    simpa only [Derivation.zero_apply,sub_zero,Llin_apply,Rlin_apply] using this
  apply comm_of_var
  intro ℓ
  simp only [L_var,R_var,Derivation.zero_apply,sub_zero]
  apply poly_ext
  intro Z
  simp only [ev_var,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply,mul_assoc]

/-- Left and right actions agree at a point intertwining their directions. -/
theorem swap (g : End K D) (hg : ∀ x, ρ (g x) * g = g * ρ x) (y : D) (f : poly K D) :
    ev g (Llin ρ (g y) f) = ev g (Rlin ρ y f) := by
  simp only [Llin_apply,Rlin_apply]
  induction f using poly_induction with
  | lin ℓ =>
    simp only [L_var,R_var,ev_var,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply,hg]
  | c k => simp
  | add f g' hf hg' => simp only [map_add,hf,hg']
  | mul f g' hf hg' =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,hf,hg']

end Actions

/-- The adjoint action written as a linear family of endomorphisms. -/
def adj (K D : Type*) [Field K] [LieRing D] [LieAlgebra K D] : D →ₗ[K] End K D :=
  LinearMap.mk₂ K (fun x y : D => ⁅x,y⁆)
    (fun _ _ _ => add_lie _ _ _) (fun _ _ _ => smul_lie _ _ _)
    (fun _ _ _ => lie_add _ _ _) (fun _ _ _ => lie_smul _ _ _)

variable {K D : Type*} [Field K] [LieRing D] [LieAlgebra K D]

@[simp] theorem adj_apply (x y : D) : adj K D x y = ⁅x,y⁆ := rfl

theorem adj_bracket (x y : D) : adj K D ⁅x,y⁆ = adj K D x * adj K D y - adj K D y * adj K D x := by
  apply LinearMap.ext
  intro z
  change ⁅⁅x,y⁆,z⁆ = ⁅x,⁅y,z⁆⁆ - ⁅y,⁅x,z⁆⁆
  rw [leibniz_lie x y z,add_sub_cancel_right]

theorem adj_intertwine (g : D →ₗ⁅K⁆ D) (x : D) :
    adj K D (g x) * g.toLinearMap = g.toLinearMap * adj K D x := by
  apply LinearMap.ext
  intro z
  exact (g.map_lie x z).symm

variable [Infinite K]

theorem commLL_adj (K : Type*) [Field K] [Infinite K] {D : Type*} [LieRing D] [LieAlgebra K D]
    (x y : D) (f : poly K D) :
    Llin (adj K D) x (Llin (adj K D) y f) =
      Llin (adj K D) y (Llin (adj K D) x f) - Llin (adj K D) ⁅x,y⁆ f :=
  commLL (adj K D) (fun u v => ⁅u,v⁆) adj_bracket x y f

theorem swap_adj (g : D →ₗ⁅K⁆ D) (y : D) (f : poly K D) :
    ev g.toLinearMap (Llin (adj K D) (g y) f) = ev g.toLinearMap (Rlin (adj K D) y f) :=
  swap (adj K D) g.toLinearMap (adj_intertwine g) y f

end
end Seaweed.LieDeriv
