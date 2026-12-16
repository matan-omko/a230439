import IndexOne.LineChain
import IndexOne.LineReindex
import IndexOne.CascadeLimitReindex

/-! # The upper bound for the type A matrix seaweed at every rank -/
noncomputable section
namespace Seaweed.Standard.Line
open Family CascadeLimit
variable (K : Type) [Field K] [CharZero K] {r : ℕ} (p : Pair r)

def sortRoots : Labels K .A r p ⊕ Offs p ≃ Signed p :=
  (Equiv.sumCongr (labels K p) (Equiv.refl _)).trans (grouped p)

def layers : Chain K r (Labels K .A r p) (Offs p) :=
  (signedChain p K).reindex (labels K p)

theorem cartan_action : (layers K p).inCartan (ordered K p (sortRoots K p)) := by
  intro i x
  apply Subtype.ext
  change ⁅(ordered K p (sortRoots K p) (.inl i)).val, (ordered K p (sortRoots K p) x).val⁆ =
    (layers K p).weight x (Pi.basisFun K (Fin r) i) • (ordered K p (sortRoots K p) x).val
  rw [ordered_diag]
  cases x with
  | inl j =>
    rw [ordered_diag,diag_comm]
    change (0 : Mat K .A r) = (0 : K) • diag K r j
    rw [zero_smul]
  | inr j =>
    rw [ordered_vec]
    exact action K i (ends p (sortRoots K p j)).1 (ends p (sortRoots K p j)).2

omit [CharZero K] in
private theorem brack (a : Row r) (u : Off a) :
    let x := u.val.val
    let y := (partner a u).val.val
    ⁅atom K x.1 x.2, atom K y.1 y.2⁆ ≠ 0 ∧
    ⁅atom K x.2 x.1, atom K y.2 y.1⁆ ≠ 0 := by
  dsimp only
  have h := (owner a u).val.property.1.ne
  rcases pair_ends a u with ⟨hl,hj,hr⟩|⟨hl,hj,hr⟩
  · rw [hl,hj,hr]
    exact ⟨bracket_ne K _ _ _ h,fun e => bracket_ne K _ _ _ h.symm
      (by rw [← lie_skew,e,neg_zero])⟩
  · rw [hl,hj,hr]
    exact ⟨fun e => bracket_ne K _ _ _ h (by rw [← lie_skew,e,neg_zero]),
      bracket_ne K _ _ _ h.symm⟩

theorem bracket_pairs : (layers K p).pairsNonzero (ordered K p (sortRoots K p)) := by
  intro u h
  have he := congrArg Subtype.val h
  rw [LieSubalgebra.coe_bracket,ordered_vec,ordered_vec] at he
  rcases u with u|u
  · exact (brack K p.1 u).1 he
  · exact (brack K p.2 u).2 he

/-- The basis, signed roots, heights, layers and matrix coefficients are constructed. -/
def upperData : UpperData ↥(algebra K .A r p) K .A r p where
  O := Offs p
  chain := layers K p
  e := ordered K p (sortRoots K p)
  labels := ⟨labels_left K p,labels_right K p⟩
  cartan := cartan_action K p
  nonzero := bracket_pairs K p

theorem upper : Family.lieIndex (family K) .A r p ≤ Family.index K .A r p :=
  (upperData K p).upper

theorem frobenius_of_test (h : Exec.test .A r p = true) :
    Family.frobenius (family K) .A r p := by
  have hz := (Family.executable K .A r (Nat.zero_le _) p).mp h
  exact (Kirillov.index_zero_iff ..).mp (Nat.eq_zero_of_le_zero ((upper K p).trans_eq hz))

end Seaweed.Standard.Line
