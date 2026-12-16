import IndexOne.LineReindex

/-!
# Rational structure constants for the type A interval basis

Both the matrix units and the trace correction are obtained by casting
their rational entries. The same is then true of every commutator.
Casting the rational basis expansion and using uniqueness gives equality
of the structure constants in every field of characteristic zero.
-/

noncomputable section
namespace Seaweed.Standard.Line
open Family

variable (K : Type) [Field K] [CharZero K] {r : ℕ} (p : Pair r)

/-- The interval basis is defined over the rationals entry by entry. -/
theorem ordered_cast (t : Fin r ⊕ Signed p) (u v : V r) :
    (ordered K p (Equiv.refl _) t).val u v =
      ((ordered ℚ p (Equiv.refl _) t).val u v : K) := by
  cases t <;> simp [diag,vec,atom,unit,Matrix.one_apply,apply_ite Rat.cast]

private def matrixEntry (u v : V r) : Module.Dual K (algebra K .A r p) :=
  (Matrix.entryLinearMap K K u v).comp (algebra K .A r p).toSubmodule.subtype

/-- Uniqueness of coordinates upgrades entrywise compatibility to all
basis coefficients, also at rank zero. -/
theorem repr_cast (x : algebra K .A r p) (y : algebra ℚ .A r p)
    (h : ∀ u v : V r, x.val u v = (y.val u v : K)) (t : Fin r ⊕ Signed p) :
    (ordered K p (Equiv.refl _)).repr x t =
      ((ordered ℚ p (Equiv.refl _)).repr y t : K) := by
  classical
  let b := ordered K p (Equiv.refl _)
  let a := ordered ℚ p (Equiv.refl _)
  let c := fun i => (a.repr y i : K)
  have hs : (∑ i, c i • b i) = x := by
    apply Subtype.ext
    apply Matrix.ext
    intro u v
    change matrixEntry K p u v (∑ i, c i • b i) = x.val u v
    rw [h, map_sum]
    have he := congrArg (matrixEntry ℚ p u v) (a.sum_repr y)
    rw [map_sum] at he
    change _ = ((matrixEntry ℚ p u v y : ℚ) : K)
    rw [← he, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, Rat.cast_mul]
    exact congrArg (c i * ·) (ordered_cast K p i u v)
  exact (congrArg (fun z => b.repr z t) hs).symm.trans
    (congrFun (b.repr_sum_self c) t)

theorem rational_constants :
    let b := ordered K p (Equiv.refl _)
    let a := ordered ℚ p (Equiv.refl _)
    ∀ i j t, b.repr ⁅b i,b j⁆ t = (a.repr ⁅a i,a j⁆ t : K) := by
  intro b a i j t
  refine repr_cast K p _ _ ?_ t
  intro u v
  change ⁅(b i).val,(b j).val⁆ u v = (⁅(a i).val,(a j).val⁆ u v : K)
  simp only [b,a,LieRing.of_associative_ring_bracket,Matrix.sub_apply,Matrix.mul_apply,
    Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,ordered_cast K]

end Seaweed.Standard.Line
end
