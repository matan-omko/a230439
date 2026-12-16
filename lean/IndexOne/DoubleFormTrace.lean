import IndexOne.DoubleForm
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The doubled pairing from two matrix representations

Cyclicity of the trace gives invariance for each representation.
For a diagonal Cartan and two triangular root halves, trace products
split into the Cartan dot product and the two opposite root pairings.
The same calculation allows arbitrary support sets with no reversed pair.
-/

noncomputable section
namespace Seaweed.DoubleForm
open Module LinearMap Transverse

variable {K n D : Type*} [Field K]

section Representation
variable [Fintype n] [DecidableEq n] [LieRing D] [LieAlgebra K D] (ρ σ : D →ₗ⁅K⁆ Matrix n n K)

def traceForm : LinearMap.BilinForm K D :=
  LinearMap.mk₂ K (fun x y => (ρ x * ρ y).trace)
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp [smul_mul_assoc])
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp [mul_smul_comm])

@[simp] theorem traceForm_apply (x y : D) : traceForm ρ x y = (ρ x * ρ y).trace := rfl

theorem trace_invariant (x y z : D) : traceForm ρ ⁅x, y⁆ z = traceForm ρ x ⁅y, z⁆ := by
  simp only [traceForm_apply, LieHom.map_lie, Ring.lie_def, sub_mul, mul_sub,
    Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle' (ρ x) (ρ z) (ρ y)]

def traceDifference := traceForm ρ - traceForm σ

theorem traceDifference_invariant (x y z : D) :
    traceDifference ρ σ ⁅x, y⁆ z = traceDifference ρ σ x ⁅y, z⁆ := by
  rw [traceDifference, BilinForm.sub_apply, BilinForm.sub_apply, trace_invariant, trace_invariant]

end Representation

section RootHalves
variable {X Y : Type*}

/-- Within a root half no two supported entries are transposes of each other. -/
def Separated (U : X → Matrix n n K) : Prop :=
  ∀ x y i j, U x i j ≠ 0 → U y j i = 0

theorem separated_of_asymm (U : X → Matrix n n K) (r : n → n → Prop)
    (hr : ∀ i j, r i j → ¬r j i) (hu : ∀ x i j, U x i j ≠ 0 → r i j) :
    Separated U := by
  intro x y i j hx
  by_contra hy
  exact hr i j (hu x i j hx) (hu y j i hy)

theorem separated_upper [Preorder n] (U : X → Matrix n n K)
    (hu : ∀ x i j, U x i j ≠ 0 → i < j) : Separated U :=
  separated_of_asymm U (· < ·) (fun _ _ => lt_asymm) hu

theorem separated_lower [Preorder n] (U : X → Matrix n n K)
    (hu : ∀ x i j, U x i j ≠ 0 → j < i) : Separated U :=
  separated_of_asymm U (fun i j => j < i) (fun _ _ => lt_asymm) hu

variable {U : X → Matrix n n K} {V : Y → Matrix n n K}

variable [Fintype n]

theorem Separated.trace_same (hu : Separated U) (x y : X) : (U x * U y).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : U x i j = 0
  · rw [h, zero_mul]
  · rw [hu x y i j h, mul_zero]

variable [DecidableEq n]

theorem Separated.trace_cartan (hu : Separated U) (a : n → K) (x : X) :
    (Matrix.diagonal a * U x).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  apply Finset.sum_eq_zero
  intro i _
  have h : U x i i = 0 := by
    by_contra hn
    exact hn (hu x x i i hn)
  rw [h, mul_zero]

theorem trace_coordinates (hu : Separated U) (hv : Separated V)
    (a b : n → K) (x x' : X) (y y' : Y) :
    ((Matrix.diagonal a + U x + V y) * (Matrix.diagonal b + U x' + V y')).trace =
      (∑ i, a i * b i) + (U x * V y').trace + (U x' * V y).trace := by
  simp only [add_mul, mul_add, Matrix.trace_add, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, hu.trace_same, hv.trace_same, hu.trace_cartan, hv.trace_cartan,
    Matrix.trace_mul_comm (U x) (Matrix.diagonal b),
    Matrix.trace_mul_comm (V y) (Matrix.diagonal b), Matrix.trace_mul_comm (V y) (U x'),
    zero_add, add_zero]
  rw [add_right_comm]

end RootHalves

section Double
variable {H X Y L : Type*} [AddCommGroup H] [Module K H] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [Fintype n] [DecidableEq n] [LieRing D] [LieAlgebra K D]

/-- The two representations use the same Cartan coordinates.
The root halves can have opposite triangular conventions in the two factors. -/
structure TraceCoordinates (P : H ≃ₗ[K] Dual K H) (R : X ≃ₗ[K] Dual K Y)
    (e : D ≃ₗ[K] Double H X Y) (ρ σ : D →ₗ⁅K⁆ Matrix n n K) where
  d : H → n → K
  U : X → Matrix n n K
  V : Y → Matrix n n K
  U' : X → Matrix n n K
  V' : Y → Matrix n n K
  sepU : Separated U
  sepV : Separated V
  sepU' : Separated U'
  sepV' : Separated V'
  first : ∀ x, ρ x = Matrix.diagonal (d (e x).1.1) + U (e x).2.1 + V (e x).2.2
  second : ∀ x, σ x = Matrix.diagonal (d (e x).1.2) + U' (e x).2.1 + V' (e x).2.2
  cartanPair : ∀ a b, P a b = ∑ i, d a i * d b i
  rootPair : ∀ x y, R x y = (U x * V y).trace - (U' x * V' y).trace

variable {P : H ≃ₗ[K] Dual K H} {R : X ≃ₗ[K] Dual K Y} {e : D ≃ₗ[K] Double H X Y}
  {ρ σ : D →ₗ⁅K⁆ Matrix n n K}

theorem TraceCoordinates.trace_eq (c : TraceCoordinates P R e ρ σ) :
    traceDifference ρ σ = form P R e := by
  ext x y
  rw [traceDifference, BilinForm.sub_apply, traceForm_apply, traceForm_apply,
    c.first x, c.first y, c.second x, c.second y,
    trace_coordinates c.sepU c.sepV, trace_coordinates c.sepU' c.sepV', form_apply, value,
    c.cartanPair, c.cartanPair, c.rootPair, c.rootPair]
  abel

theorem TraceCoordinates.invariant (c : TraceCoordinates P R e ρ σ) (u v w : D) :
    form P R e ⁅u, v⁆ w = form P R e u ⁅v, w⁆ := by
  rw [← c.trace_eq]
  exact traceDifference_invariant _ _ _ _ _

/-- The trace realization supplies invariance, including for mixed root brackets. -/
theorem lagrangian_trace [FiniteDimensional K D] [LieRing L] [LieAlgebra K L]
    (c : TraceCoordinates P R e ρ σ) (C : X →ₗ[K] Y) (i : L →ₗ⁅K⁆ D)
    (hi : Function.Injective i) (hq : (range i.toLinearMap).map e.toLinearMap = q H C)
    (hC : ∀ x y, R x (C y) + R y (C x) = 0) :
    Kirillov.Lagrangian i (traceDifference ρ σ) := by
  rw [c.trace_eq]
  exact lagrangian P R e C i hi hq hC c.invariant

end Double

end Seaweed.DoubleForm
