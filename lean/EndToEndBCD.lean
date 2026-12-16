import IndexOne.MatrixRank
import IndexOne.BCDFlagFork

/-!
# From coordinate flag intersections to the B/C/D index and executable test

The input algebra can be any Lie subalgebra with the indicated membership
criterion. The upper flag is specified by the first row, the opposite flag
by the second. Both are flags of actual coordinate subspaces of the defining
representation, with the signed choice at the D fork. No assumption on the
index, root generators, or pair of rows is required.
-/

namespace A230439.BCD
open Seaweed Seaweed.Standard Seaweed.Standard.Fold Module Matrix

variable (K : Type) [Field K] [CharZero K] (X : Family) (hx : X ≠ .A)
    (r : ℕ) (hr : X.startsAt ≤ r) (p : Family.Pair r)
    (q : LieSubalgebra K (Mat K X r))
    (hq : ∀ m : Mat K X r, m ∈ q ↔
      mᵀ * formM K X r + formM K X r * m = 0 ∧
      PreservesStandardFlag K X p.1 false m ∧ PreservesStandardFlag K X p.2 true m)

include hx hr hq

private theorem eq_standard : q = standard K X r p := by
  rw [standard_eq K X r hr p]
  apply LieSubalgebra.ext
  intro m
  exact (hq m).trans (mem_iff_standard_flags K X hx hr p.swap m).symm

/-- The least coadjoint stabilizer dimension of the matrix algebra is the
codimension of the sum plus the dimension of the intersection. -/
theorem matrix_index :
    Kirillov.index K ↥q =
      (r - finrank K (Family.spans K X r p.1 ⊔ Family.spans K X r p.2 :
        Seaweed.Classical.RootSpan K r)) +
      finrank K (Family.spans K X r p.1 ⊓ Family.spans K X r p.2 :
        Seaweed.Classical.RootSpan K r) := by
  rw [eq_standard K X hx r hr p q hq]
  exact Seaweed.Standard.matrix_index K X r hr p

/-- The Boolean procedure detects exactly the existence of a functional
with nondegenerate commutator form on this Lie algebra. -/
theorem witness_iff :
    Exec.test X r p = true ↔ ∃ f : Dual K ↥q, (Kirillov.form f).Nondegenerate := by
  rw [eq_standard K X hx r hr p q hq]
  exact (matrix_frobenius K X r hr p).symm

#print axioms A230439.BCD.matrix_index
#print axioms A230439.BCD.witness_iff


/-- A statement with only matrices, the form and the coordinate flags. -/
def allowed (m : Mat K X r) : Prop :=
  mᵀ * formM K X r + formM K X r * m = 0 ∧
    PreservesStandardFlag K X p.1 false m ∧ PreservesStandardFlag K X p.2 true m

def hasWitness : Prop :=
  ∃ f : Dual K (Mat K X r), ∀ x, allowed K X r p x →
    (∀ y, allowed K X r p y → f (x*y-y*x) = 0) → x = 0

omit hq in
theorem commutator_iff : hasWitness K X r p ↔ Exec.test X r p = true := by
  let s := standard K X r p
  have mem (m : Mat K X r) : m ∈ s ↔ allowed K X r p m :=
    standard_flags K X r hr p hx m
  rw [← matrix_frobenius K X r hr]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨s.toSubmodule.dualRestrict f,?_⟩
    intro x hx'
    apply Subtype.ext
    exact h x.val ((mem _).mp x.property) (fun y hy => hx' ⟨y,(mem _).mpr hy⟩)
  · rintro ⟨g,h⟩
    obtain ⟨f,hf⟩ := (show Function.Surjective s.toSubmodule.dualRestrict from
      LinearMap.dualMap_surjective_iff.mpr s.toSubmodule.injective_subtype) g
    subst g
    refine ⟨f,fun x hx' he => ?_⟩
    let u : s := ⟨x,(mem _).mpr hx'⟩
    have hu : u = 0 := h u (fun y => he y.val ((mem _).mp y.property))
    exact congrArg Subtype.val hu

omit hq in
theorem count :
    Nat.card {p : Family.Pair r // hasWitness K X r p} = Exec.total X r := by
  rw [← count_frobenius K X r hr]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p =>
    (commutator_iff K X hx r hr p).trans (matrix_frobenius K X r hr p).symm)

#print axioms A230439.BCD.commutator_iff
#print axioms A230439.BCD.count

end A230439.BCD

namespace A230439.BCD
open Seaweed Seaweed.Standard Family
def noneSelected : Pair 4 := (fun _ => false, fun _ => true)
def oneSelected : Pair 4 := (fun _ => false, fun i => decide (i ≠ 0))

private theorem residual (X : Family) (hx : X ≠ .A) (a : Fin 4 → Bool) (ha : a 1 = true) :
    Residual X 4 (fun _ => false,a) := by
  refine ⟨hx, by decide, fun h => (by decide : (4 : ℕ) ≠ 2) h.2, ?_, ?_, ?_⟩
  · rintro ⟨i,h,_⟩
    contradiction
  · intro h
    exact (by decide : false ≠ true) ((congrFun h 1).trans ha)
  · intro h
    apply h.1 0 1 rfl rfl
    unfold adjacent
    split <;> decide

/-- Both branches of the previously uncovered class, in each folded family. -/
theorem formerly_residual (K : Type) [Field K] [CharZero K] (X : Family) (hx : X ≠ .A) :
    Residual X 4 noneSelected ∧ Residual X 4 oneSelected ∧
    Kirillov.index K ↥(standard K X 4 noneSelected) = 0 ∧
    Kirillov.index K ↥(standard K X 4 oneSelected) ≠ 0 := by
  refine ⟨residual X hx _ rfl, residual X hx _ rfl, ?_⟩
  have hr : X.startsAt ≤ 4 := by cases X <;> decide
  simp only [ne_eq, Kirillov.index_zero_iff, matrix_frobenius K X 4 hr]
  cases X
  · contradiction
  all_goals decide +kernel

#print axioms A230439.BCD.formerly_residual
end A230439.BCD
