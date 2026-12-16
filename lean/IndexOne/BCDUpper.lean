import IndexOne.BCDChain
import IndexOne.BCDBasis
import IndexOne.BCDAction
import IndexOne.StandardCartanBase

/-! # The upper bound from concrete B, C and D brackets -/
noncomputable section
namespace Seaweed.Standard.Fold
open Family CascadeLimit Matrix
variable (K : Type) [Field K] [CharZero K] (X : Family) (hx : X ≠ .A)
    {r : ℕ} (hr : X.startsAt ≤ r) (p : Pair r)

omit [CharZero K] in
include hx in
theorem signed_action (i : Fin r) (t : Signed X p) :
    ⁅diagonal K X r i,signedVec K X p t⁆ =
    signedRoot K X p t (Pi.basisFun K (Fin r) i) • signedVec K X p t := by
  rcases t with x|x
  · exact action K X hx i x.val x.property.1
  · exact action_neg K X hx i x.val x.property.1

theorem layers_action :
    (layers K X hx hr p).inCartan (ordered K X hx hr p (sortRoots K X hx hr p)) := by
  intro i x
  apply Subtype.ext
  let e := ordered K X hx hr p (sortRoots K X hx hr p)
  change ⁅(e (.inl i)).val,(e x).val⁆ =
    (layers K X hx hr p).weight x (Pi.basisFun K (Fin r) i) • (e x).val
  unfold e
  rw [ordered_diag]
  cases x with
  | inl j =>
    rw [ordered_diag,diagonal_commute]
    change (0 : Mat K X r) = (0 : K) • diagonal K X r j
    rw [zero_smul]
  | inr j =>
    rw [ordered_vec]
    exact signed_action K X hx p i (sortRoots K X hx hr p j)

omit [CharZero K] in
theorem transpose_bracket {u v : Mat K X r} (h : ⁅u,v⁆ ≠ 0) : ⁅uᵀ,vᵀ⁆ ≠ 0 := by
  intro he
  have hh := congrArg Matrix.transpose he
  rw [LieRing.of_associative_ring_bracket, Matrix.transpose_sub, transpose_mul,transpose_mul,
    transpose_transpose,transpose_transpose,transpose_zero] at hh
  exact h (sub_eq_zero.mpr (sub_eq_zero.mp hh).symm)

theorem bracket_pairs :
    (layers K X hx hr p).pairsNonzero (ordered K X hx hr p (sortRoots K X hx hr p)) := by
  intro u h
  have he := congrArg Subtype.val h
  rw [LieSubalgebra.coe_bracket,ordered_vec,ordered_vec] at he
  rcases u with u|u
  · exact (matching K X hx hr p.1 u).2.2.2.2.2.2 he
  · exact transpose_bracket K X (matching K X hx hr p.2 u).2.2.2.2.2.2 he

def upperData : UpperData ↥(algebra K X r p) K X r p where
  O := Offs X p
  chain := layers K X hx hr p
  e := ordered K X hx hr p (sortRoots K X hx hr p)
  labels := ⟨labels_left K X hx hr p,labels_right K X hx hr p⟩
  cartan := layers_action K X hx hr p
  nonzero := bracket_pairs K X hx hr p

include hx hr in
theorem upper : lieIndex (family K) X r p ≤ X.index K r p :=
  (upperData K X hx hr p).upper

end Seaweed.Standard.Fold
