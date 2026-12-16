import IndexOne.BCDClassical
import Mathlib.Algebra.Lie.Classical

/-!
# Identification with Mathlib's split classical Lie algebras

Relabeling the two halves gives Mathlib's canonical symplectic form
and its split even orthogonal form. In odd orthogonal dimension
Mathlib assigns coefficient two to the middle vector. Doubling one
isotropic block in its basis then gives twice the reflected form.
No square roots or algebraic closure are required.
-/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix LieAlgebra

variable {r : ℕ}

private def posB : Unit ⊕ Fin r ⊕ Fin r → Point .B r
  | .inl _ => ⟨r,by simp [size]; omega⟩
  | .inr (.inl i) => ⟨i.val,by simp [size]; omega⟩
  | .inr (.inr i) => ⟨2*r-i.val,by simp [size]; omega⟩

private def posC : Fin r ⊕ Fin r → Point .C r
  | .inl i => ⟨2*r-1-i.val,by simp [size]; omega⟩
  | .inr i => ⟨i.val,by simp [size]; omega⟩

private def posD : Fin r ⊕ Fin r → Point .D r
  | .inl i => ⟨i.val,by simp [size]; omega⟩
  | .inr i => ⟨2*r-1-i.val,by simp [size]; omega⟩

def orderB (r : ℕ) : Unit ⊕ Fin r ⊕ Fin r ≃ Point .B r :=
  Equiv.ofBijective posB <| by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (i|i|i) (j|j|j) <;> simp [posB,Fin.ext_iff] <;> omega
    · simp [Point,size]; omega

def orderC (r : ℕ) : Fin r ⊕ Fin r ≃ Point .C r :=
  Equiv.ofBijective posC <| by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (i|i) (j|j) <;> simp [posC,Fin.ext_iff] <;> omega
    · simp [Point,size]; omega

def orderD (r : ℕ) : Fin r ⊕ Fin r ≃ Point .D r :=
  Equiv.ofBijective posD <| by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (i|i) (j|j) <;> simp [posD,Fin.ext_iff] <;> omega
    · simp [Point,size]; omega

variable (K : Type) [Field K]

theorem formC_reindex (r : ℕ) :
    reindexAlgEquiv K K (orderC r).symm (formM K .C r) = Matrix.J (Fin r) K := by
  ext (i|i) (j|j) <;>
    simp [reindexAlgEquiv_apply,reindex_apply,form_apply,orderC,posC,size,
      Matrix.J,Matrix.one_apply,Fin.ext_iff] <;>
    first | omega | split_ifs <;> first | omega | simp

theorem formD_reindex (r : ℕ) :
    reindexAlgEquiv K K (orderD r).symm (formM K .D r) = Orthogonal.JD (Fin r) K := by
  ext (i|i) (j|j) <;>
    simp [reindexAlgEquiv_apply,reindex_apply,form_apply,orderD,posD,size,
      Orthogonal.JD,Matrix.one_apply,Fin.ext_iff] <;>
    first | omega | split_ifs <;> first | omega | simp

def scaleB : Unit ⊕ Fin r ⊕ Fin r → K
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem formB_reindex (r : ℕ) :
    (Matrix.diagonal (scaleB K (r := r)))ᵀ * Orthogonal.JB (Fin r) K *
      Matrix.diagonal (scaleB K) =
    (2 : K) • reindexAlgEquiv K K (orderB r).symm (formM K .B r) := by
  rw [Matrix.diagonal_transpose]
  ext (i|i|i) (j|j|j) <;>
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul] <;>
    simp [scaleB,reindexAlgEquiv_apply,reindex_apply,form_apply,orderB,posB,size,
      Orthogonal.JB,Orthogonal.JD,Matrix.one_apply,Fin.ext_iff] <;>
    first | omega | split_ifs <;> first | omega | simp

variable [CharZero K]

theorem scaleB_isUnit (r : ℕ) : IsUnit (Matrix.diagonal (scaleB K (r := r))) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_diagonal,isUnit_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  rintro (i|i|i) _ <;> simp [scaleB]

/-- Transport the full algebra into any relabeling of the natural representation. -/
def fullEquivReindex (X : Family) (hx : X ≠ .A) (hr : X.startsAt ≤ r)
    {n : Type} [Fintype n] [DecidableEq n] (e : n ≃ Point X r) :
    Sea K X (r := r) (fun _ => false,fun _ => false) ≃ₗ⁅K⁆
      skewAdjointMatricesLieSubalgebra (reindexAlgEquiv K K e.symm (formM K X r)) :=
  (LieEquiv.ofEq (algebra K X r (fun _ => false,fun _ => false))
    (skewAdjointMatricesLieSubalgebra (formM K X r))
    (by rw [full_eq_skewAdjoint K X hx hr])).trans
    (skewAdjointMatricesLieSubalgebraEquivTranspose _ _ (fun _ => rfl))

/-- With every simple root allowed the type C algebra is Mathlib's `sp`. -/
def fullEquivSp (hr : Family.C.startsAt ≤ r) :
    Sea K .C (r := r) (fun _ => false,fun _ => false) ≃ₗ⁅K⁆
      Symplectic.sp (Fin r) K :=
  (fullEquivReindex K .C (by decide) hr (orderC r)).trans
    (LieEquiv.ofEq _ _ (by rw [formC_reindex]; rfl))

/-- With every simple root allowed the type D algebra is Mathlib's `typeD`. -/
def fullEquivTypeD (hr : Family.D.startsAt ≤ r) :
    Sea K .D (r := r) (fun _ => false,fun _ => false) ≃ₗ⁅K⁆
      Orthogonal.typeD (Fin r) K :=
  (fullEquivReindex K .D (by decide) hr (orderD r)).trans
    (LieEquiv.ofEq _ _ (by rw [formD_reindex]; rfl))

/-- With every simple root allowed the type B algebra is Mathlib's `typeB`. -/
def fullEquivTypeB (hr : Family.B.startsAt ≤ r) :
    Sea K .B (r := r) (fun _ => false,fun _ => false) ≃ₗ⁅K⁆
      Orthogonal.typeB (Fin r) K := by
  let P := Matrix.diagonal (scaleB K (r := r))
  let e := skewAdjointMatricesLieSubalgebraEquiv (Orthogonal.JB (Fin r) K)
    P (scaleB_isUnit K r).invertible
  refine (fullEquivReindex K .B (by decide) hr (orderB r)).trans
    ((LieEquiv.ofEq _ _ ?_).trans e.symm)
  dsimp only [P]
  rw [formB_reindex]
  ext A
  exact (mem_skewAdjointMatricesLieSubalgebra_unit_smul
    (Units.mk0 (2 : K) (by norm_num)) _ A).symm

end Seaweed.Standard.Fold
