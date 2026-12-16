import IndexOne.LieDerivBase

/-!
# Polynomial differentiation by a linear vector field

Restrict to a line Z + t • A Z. Over an infinite field its values determine
a univariate polynomial uniquely. Differentiating that polynomial at zero
defines an operator on polynomial *functions*, without choosing a basis.
-/
namespace Seaweed.LieDeriv
open Module Polynomial
noncomputable section
variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D]

/-- A certificate for the derivative of p at Z in the direction A Z. -/
def Slope (A : End K (End K D)) (f : poly K D) (Z : End K D) (v : K) : Prop :=
  ∃ p : K[X], (∀ t : K, p.eval t = ev (Z + t • A Z) f) ∧ (derivative p).eval 0 = v

namespace Slope
variable {A : End K (End K D)} {f g : poly K D} {Z : End K D} {v w : K}

theorem var' (A : End K (End K D)) (ℓ : Dual K (End K D)) (Z : End K D) :
    Slope A (var ℓ) Z (ℓ (A Z)) := by
  refine ⟨C (ℓ Z) + X * C (ℓ (A Z)),?_,?_⟩
  · intro t
    simp [smul_eq_mul]
    exact mul_comm _ _
  · simp [derivative_mul]

theorem const (A : End K (End K D)) (k : K) (Z : End K D) :
    Slope A (algebraMap K _ k) Z 0 :=
  ⟨C k, fun _ => eval_C, by simp⟩

theorem add (hf : Slope A f Z v) (hg : Slope A g Z w) :
    Slope A (f + g) Z (v + w) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p+q, fun t => by simp [hp,hq], by simp⟩

theorem mul (hf : Slope A f Z v) (hg : Slope A g Z w) :
    Slope A (f * g) Z (ev Z f * w + ev Z g * v) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  refine ⟨p*q,fun t => by simp [hp,hq],?_⟩
  simp only [derivative_mul,eval_add,eval_mul,hp,hq,zero_smul,add_zero]
  rw [add_comm,mul_comm _ (ev Z g)]

theorem unique [Infinite K] (hv : Slope A f Z v) (hw : Slope A f Z w) : v = w := by
  obtain ⟨p,hp,rfl⟩ := hv
  obtain ⟨q,hq,rfl⟩ := hw
  rw [Polynomial.funext (p := p) (q := q) (fun t => (hp t).trans (hq t).symm)]

end Slope

private theorem exists_slope (A : End K (End K D)) (f : poly K D) :
    ∃ g : poly K D, ∀ Z, Slope A f Z (ev Z g) := by
  induction f using poly_induction with
  | lin ℓ => exact ⟨var (ℓ.comp A),Slope.var' A ℓ⟩
  | c k => exact ⟨0,Slope.const A k⟩
  | add f g hf hg =>
    obtain ⟨u,hu⟩ := hf
    obtain ⟨v,hv⟩ := hg
    exact ⟨u+v,fun Z => (hu Z).add (hv Z)⟩
  | mul f g hf hg =>
    obtain ⟨u,hu⟩ := hf
    obtain ⟨v,hv⟩ := hg
    exact ⟨f*v + g*u,fun Z => (hu Z).mul (hv Z)⟩

variable [Infinite K]

/-- Differentiation on the algebra of polynomial functions along Z ↦ A Z. -/
def along (A : End K (End K D)) : Derivation K (poly K D) (poly K D) where
  toFun f := (exists_slope A f).choose
  map_add' f g := poly_ext fun Z =>
    ((exists_slope A (f+g)).choose_spec Z).unique
      (((exists_slope A f).choose_spec Z).add ((exists_slope A g).choose_spec Z))
  map_smul' k f := by
    apply poly_ext
    intro Z
    simp only [RingHom.id_apply]
    have h := (Slope.const A k Z).mul ((exists_slope A f).choose_spec Z)
    rw [Algebra.smul_def]
    apply Slope.unique ((exists_slope A _).choose_spec Z)
    simpa [Algebra.smul_def] using h
  map_one_eq_zero' := by
    apply poly_ext
    intro Z
    apply Slope.unique ((exists_slope A _).choose_spec Z)
    simpa using Slope.const A 1 Z
  leibniz' f g := poly_ext fun Z =>
    ((exists_slope A (f*g)).choose_spec Z).unique
      (((exists_slope A f).choose_spec Z).mul ((exists_slope A g).choose_spec Z))

theorem along_slope (A : End K (End K D)) (f : poly K D) (Z : End K D) :
    Slope A f Z (ev Z (along A f)) :=
  (exists_slope A f).choose_spec Z

theorem along_var (A : End K (End K D)) (ℓ : Dual K (End K D)) :
    along A (var ℓ) = var (ℓ.comp A) :=
  poly_ext fun Z => ((exists_slope A _).choose_spec Z).unique (Slope.var' A ℓ Z)

omit [Infinite K] in
theorem ext_deriv {U V : Derivation K (poly K D) (poly K D)}
    (he : ∀ ℓ, U (var ℓ) = V (var ℓ)) : U = V := by
  apply Derivation.ext
  intro f
  induction f using poly_induction with
  | lin ℓ => exact he ℓ
  | c k => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg]
  | mul f g hf hg => rw [Derivation.leibniz,Derivation.leibniz,hf,hg]

def alongLin : End K (End K D) →ₗ[K] Derivation K (poly K D) (poly K D) where
  toFun := along
  map_add' A B := by
    apply ext_deriv
    intro ℓ
    change along (A+B) _ = along A _ + along B _
    rw [along_var,along_var,along_var]
    apply poly_ext
    intro Z
    simp
  map_smul' c A := by
    apply ext_deriv
    intro ℓ
    change along (c • A) _ = c • along A _
    rw [along_var,along_var]
    apply poly_ext
    intro Z
    simp

variable (ρ : D →ₗ[K] End K D)

/-- Left multiplication by ρ x as the direction field. -/
def L : D →ₗ[K] Derivation K (poly K D) (poly K D) :=
  alongLin.comp ((LinearMap.mul K (End K D)).comp ρ)

/-- Right multiplication by ρ x as the direction field. -/
def R : D →ₗ[K] Derivation K (poly K D) (poly K D) :=
  alongLin.comp ((LinearMap.mul K (End K D)).flip.comp ρ)

theorem L_var (x : D) (ℓ : Dual K (End K D)) :
    L ρ x (var ℓ) = var (ℓ.comp (LinearMap.mulLeft K (ρ x))) :=
  along_var _ ℓ

theorem R_var (x : D) (ℓ : Dual K (End K D)) :
    R ρ x (var ℓ) = var (ℓ.comp (LinearMap.mulRight K (ρ x))) :=
  along_var _ ℓ

/-- Underlying linear operators for the left action. -/
def Llin : D →ₗ[K] End K (poly K D) where
  toFun x := (L ρ x).toLinearMap
  map_add' x y := congrArg Derivation.toLinearMap ((L ρ).map_add x y)
  map_smul' c x := congrArg Derivation.toLinearMap ((L ρ).map_smul c x)

/-- Underlying linear operators for the right action. -/
def Rlin : D →ₗ[K] End K (poly K D) where
  toFun x := (R ρ x).toLinearMap
  map_add' x y := congrArg Derivation.toLinearMap ((R ρ).map_add x y)
  map_smul' c x := congrArg Derivation.toLinearMap ((R ρ).map_smul c x)

theorem Llin_apply (x : D) (f : poly K D) : Llin ρ x f = L ρ x f := rfl
theorem Rlin_apply (x : D) (f : poly K D) : Rlin ρ x f = R ρ x f := rfl

end
end Seaweed.LieDeriv
