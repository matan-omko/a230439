import IndexOne.BCDBasis
import IndexOne.IndexDescent

/-!
# Rational structure constants for the signed classical basis

The diagonal generators and signed root vectors have integral entries.
The same is then true of every commutator.
Casting the rational basis expansion and using uniqueness gives equality
of the structure constants in every field of characteristic zero.
-/

noncomputable section
namespace Seaweed.Standard.Fold
open Family

variable (K : Type) [Field K] [CharZero K] (X : Family) (hx : X ≠ .A) {r : ℕ}
  (hr : X.startsAt ≤ r) (p : Pair r)
include hx hr

/-- The signed basis is defined over the rationals entry by entry. -/
theorem ordered_cast (t : Fin r ⊕ Signed X p) (u v : Fin (size X r)) :
    (ordered K X hx hr p (Equiv.refl _) t).val u v =
      ((ordered ℚ X hx hr p (Equiv.refl _) t).val u v : K) := by
  rcases t with i|⟨t,h⟩|⟨t,h⟩
  · simp [diagonal,unit,apply_ite Rat.cast]
  all_goals
    cases t <;> simp [signedVec,vec,unit,apply_ite Rat.cast] <;> split <;>
      simp [unit,apply_ite Rat.cast]

private def matrixEntry (u v : Fin (size X r)) : Module.Dual K (algebra K X r p) :=
  (Matrix.entryLinearMap K K u v).comp (algebra K X r p).toSubmodule.subtype

/-- Uniqueness of coordinates upgrades entrywise compatibility to all
basis coefficients, also at rank zero. -/
theorem repr_cast (x : algebra K X r p) (y : algebra ℚ X r p)
    (h : ∀ u v : Fin (size X r), x.val u v = (y.val u v : K)) (t : Fin r ⊕ Signed X p) :
    (ordered K X hx hr p (Equiv.refl _)).repr x t =
      ((ordered ℚ X hx hr p (Equiv.refl _)).repr y t : K) := by
  classical
  let b := ordered K X hx hr p (Equiv.refl _)
  let a := ordered ℚ X hx hr p (Equiv.refl _)
  let c := fun i => (a.repr y i : K)
  have hs : (∑ i, c i • b i) = x := by
    apply Subtype.ext
    apply Matrix.ext
    intro u v
    change matrixEntry K X p u v (∑ i, c i • b i) = x.val u v
    rw [h, map_sum]
    have he := congrArg (matrixEntry ℚ X p u v) (a.sum_repr y)
    rw [map_sum] at he
    change _ = ((matrixEntry ℚ X p u v y : ℚ) : K)
    rw [← he, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, Rat.cast_mul]
    exact congrArg (c i * ·) (ordered_cast K X hx hr p i u v)
  exact (congrArg (fun z => b.repr z t) hs).symm.trans
    (congrFun (b.repr_sum_self c) t)

theorem rational_constants :
    let b := ordered K X hx hr p (Equiv.refl _)
    let a := ordered ℚ X hx hr p (Equiv.refl _)
    ∀ i j t, b.repr ⁅b i,b j⁆ t = (a.repr ⁅a i,a j⁆ t : K) := by
  intro b a i j t
  refine repr_cast K X hx hr p _ _ ?_ t
  intro u v
  change ⁅(b i).val,(b j).val⁆ u v = (⁅(a i).val,(a j).val⁆ u v : K)
  simp only [b,a,LieRing.of_associative_ring_bracket,Matrix.sub_apply,Matrix.mul_apply,
    Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,ordered_cast K X hx hr p]

theorem rational :
    Family.lieIndex (family K) X r p = Family.lieIndex (family ℚ) X r p := by
  classical
  exact Kirillov.rational_index K (ordered K X hx hr p (Equiv.refl _))
    (ordered ℚ X hx hr p (Equiv.refl _)) (rational_constants K X hx hr p)

end Seaweed.Standard.Fold
end
