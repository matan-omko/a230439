import IndexOne.BCDSkewSpan

/-!
# The ambient orthogonal and symplectic algebras

The signed root span of the full rows equals the space of skew-adjoint
matrices. In one direction each root vector is skew-adjoint. In the
other direction project the matrix units to their skew-adjoint parts.
Every generated algebra belongs to this span, for arbitrary rows.
-/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix

variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}

private theorem expansion (m : Mat K X r) :
    m = ∑ i : Point X r, ∑ j : Point X r, m i j • unit K X r i j := by
  ext a b
  simp [Matrix.sum_apply,Matrix.smul_apply,unit,Fin.val_inj,ite_and]

include hx
theorem sk_mem (m : Mat K X r) : sk K X m ∈ ambient K X r := by
  rw [expansion K X m,sk,map_sum]
  simp only [map_sum,map_smul]
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro j _
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (sk_mem_unit K X hx i j)

theorem ambient_skew (m : Mat K X r) (hm : m ∈ ambient K X r) : Skew K X m := by
  unfold ambient at hm
  induction hm using Submodule.span_induction with
  | mem m h =>
    rcases h with ⟨i|i|i,rfl⟩
    · exact diagonal_skew K X hx i
    · exact vec_skew K X hx _ i.property.1
    · exact skew_transpose K X _ (vec_skew K X hx _ i.property.1)
  | zero => rw [Skew,map_zero,neg_zero]
  | add _ _ _ _ ha hb => rw [Skew,map_add,ha,hb,neg_add,add_comm]
  | smul c _ _ ha => rw [Skew,map_smul,ha,smul_neg]

variable [CharZero K]

theorem ambient_iff (m : Mat K X r) : m ∈ ambient K X r ↔ Skew K X m := by
  refine ⟨ambient_skew K X hx m,fun h => ?_⟩
  have e := sk_mem K X hx m
  rw [sk,h,sub_neg_eq_add,← two_smul K] at e
  have f := Submodule.smul_mem _ ((2 : K)⁻¹) e
  rwa [inv_smul_smul₀ (two_ne_zero' K)] at f

theorem ambient_span (hr : X.startsAt ≤ r) (p : Pair r) (m : Sea K X p) :
    m.val ∈ Submodule.span K
      (Set.range (basisVec K X (r := r) (fun _ => false,fun _ => false))) :=
  (ambient_iff K X hx _).mpr (sea_skew K X hx hr p m)

end Seaweed.Standard.Fold
