import IndexOne.LineBase
import IndexOne.StandardSimplePos

/-!
# Coordinates and brackets for the type A interval basis

A diagonal coordinate is read by subtracting the last diagonal entry.
The common scalar correction therefore cancels. A signed interval is read
at its ordered pair of endpoints, with the two signs in opposite triangles.
-/

noncomputable section
namespace Seaweed.Standard.Line
open Module Family Seaweed.Classical

variable (K : Type) [Field K] {r : ℕ} (p : Pair r)

theorem ends_ne (x : Signed p) : (ends p x).1 ≠ (ends p x).2 := by
  cases x with
  | inl u => exact u.property.1.ne
  | inr u => exact u.property.1.ne'

theorem ends_injective : Function.Injective (ends p) := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have he : x.val = y.val.swap := h
    have hl := x.property.1
    rw [he] at hl
    exact (not_lt_of_ge y.property.1.le hl).elim
  · have he : y.val = x.val.swap := h.symm
    have hl := y.property.1
    rw [he] at hl
    exact (not_lt_of_ge x.property.1.le hl).elim
  · exact congrArg Sum.inr (Subtype.ext (Prod.swap_injective h))

private theorem atom_at (a b i j : V r) :
    atom K i j a b = if a = i ∧ b = j then 1 else 0 := by
  simp [atom, unit, size, Fin.val_inj]

private theorem atom_diag_zero (v : V r) (x : Signed p) : vec K p x v v = 0 := by
  rw [vec, atom_at, if_neg]
  exact fun h => ends_ne p x (h.1.symm.trans h.2)

private theorem off_diag_zero (i : Fin r) (x : Signed p) :
    diag K r i (ends p x).1 (ends p x).2 = 0 := by
  rw [diag, Matrix.sub_apply, atom_at, Matrix.smul_apply, Matrix.one_apply,
    if_neg (ends_ne p x), smul_zero, sub_zero, if_neg]
  exact fun h => ends_ne p x (h.1.trans h.2.symm)

private def readCoord : Fin r ⊕ Signed p → Dual K (Mat K .A r) :=
  Sum.elim (fun i => Matrix.entryLinearMap K K i.castSucc i.castSucc -
    Matrix.entryLinearMap K K (Fin.last r) (Fin.last r))
    (fun x => Matrix.entryLinearMap K K (ends p x).1 (ends p x).2)

private theorem readCoord_apply (x y : Fin r ⊕ Signed p) [Decidable (x = y)] :
    readCoord K p x (basisVec K p y) = if x = y then 1 else 0 := by
  classical
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      change diag K r j i.castSucc i.castSucc - diag K r j (Fin.last r) (Fin.last r) = _
      simp [diag, Matrix.sub_apply, atom_at, Matrix.smul_apply, Matrix.one_apply, size]
      exact (Fin.castSucc_ne_last j).symm
    | inr v =>
      change vec K p v i.castSucc i.castSucc - vec K p v (Fin.last r) (Fin.last r) = _
      simp [atom_diag_zero]
  | inr u =>
    cases y with
    | inl j =>
      change diag K r j (ends p u).1 (ends p u).2 = _
      simp [off_diag_zero]
    | inr v =>
      change vec K p v (ends p u).1 (ends p u).2 = _
      rw [vec,atom_at]
      simp only [← Prod.ext_iff, (ends_injective p).eq_iff]
      simp

theorem independent : LinearIndependent K (basisVec K p) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc x
  have h := congrArg (readCoord K p x) hc
  simpa [-Fintype.sum_sum_type, map_sum, map_smul, readCoord_apply] using h

private theorem atom_prod (i j u v : V r) :
    atom K i j * atom K u v = if j = u then atom K i v else 0 := by
  have hj : j.val < size .A r := j.isLt
  rw [atom,atom,unit_mul_unit]
  simp only [hj,and_true,Fin.val_inj,atom]

private theorem coord_basis (i : Fin r) (j : V r) :
    coord K r j.val (Pi.basisFun K (Fin r) i) = if j = i.castSucc then 1 else 0 := by
  refine Fin.lastCases ?_ (fun t => ?_) j
  · rw [if_neg (Fin.castSucc_ne_last i).symm]
    simp [coord]
  · simp [coord,t.isLt,Cascade.Atom.form,Pi.basisFun_apply,Pi.single_apply]

theorem action (i : Fin r) (j k : V r) :
    ⁅diag K r i,atom K j k⁆ = root K j k (Pi.basisFun K (Fin r) i) • atom K j k := by
  rw [diag, LieRing.of_associative_ring_bracket, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_sub_sub_cancel_right,
    atom_prod, atom_prod, root, LinearMap.sub_apply, coord_basis, coord_basis, sub_smul]
  by_cases hj : j = i.castSucc <;> by_cases hk : k = i.castSucc <;>
    simp [hj,hk,Ne.symm]

theorem diag_comm (i j : Fin r) : ⁅diag K r i,diag K r j⁆ = 0 := by
  have ha := action K i j.castSucc j.castSucc
  rw [root,sub_self,LinearMap.zero_apply,zero_smul] at ha
  conv_lhs => arg 2; unfold diag
  rw [lie_sub,ha,lie_smul,LieRing.of_associative_ring_bracket,mul_one,one_mul,sub_self,
    smul_zero,sub_zero]

theorem bracket_ne (i j k : V r) (h : i ≠ k) :
    ⁅atom K i j,atom K j k⁆ ≠ 0 := by
  rw [LieRing.of_associative_ring_bracket, atom_prod, atom_prod,
    if_pos rfl, if_neg h.symm,sub_zero]
  intro he
  have ht := atom_at K i k i k
  rw [he,Matrix.zero_apply,if_pos ⟨rfl,rfl⟩] at ht
  exact zero_ne_one ht

end Seaweed.Standard.Line
end
