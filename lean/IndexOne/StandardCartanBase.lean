import IndexOne.MatrixSeaweed

/-! # Diagonal generators in the four classical matrix models -/
namespace Seaweed.Standard
open Module Family

variable (K : Type) [Field K] (X : Family) (r : ℕ)

/-- The first r diagonal positions distinguish all Cartan generators. -/
def pivot (i : Fin r) : Fin (size X r) :=
  ⟨i.val, by cases X <;> simp only [size] <;> omega⟩

theorem diagonal_pivot (i j : Fin r) :
    diagonal K X r j (pivot X r i) (pivot X r i) = if i = j then 1 else 0 := by
  have h : i.val ≠ (if X = .A then r else mirror X r j) := by
    cases X <;> simp [mirror,size] <;> omega
  simp [diagonal,unit,pivot,h,Fin.val_inj]

theorem diagonal_independent : LinearIndependent K (diagonal K X r) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h := congrArg (fun m : Mat K X r => m (pivot X r i) (pivot X r i)) hc
  simpa [Matrix.sum_apply,Matrix.smul_apply,diagonal_pivot] using h

theorem diagonal_dim :
    finrank K (Submodule.span K (Set.range (diagonal K X r))) = r := by
  rw [finrank_span_eq_card (diagonal_independent K X r), Fintype.card_fin]

theorem diagonal_off (i : Fin r) (a b : Fin (size X r)) (h : a ≠ b) :
    diagonal K X r i a b = 0 := by
  have hz (k : ℕ) : unit K X r k k a b = 0 := by
    rw [unit, Matrix.of_apply, if_neg]
    exact fun hh => h (Fin.ext (hh.1.trans hh.2.symm))
  simp [diagonal,hz]

theorem span_diagonal (a : Mat K X r)
    (ha : a ∈ Submodule.span K (Set.range (diagonal K X r))) :
    a = Matrix.diagonal (fun i => a i i) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp
  rw [Matrix.diagonal_apply_ne _ he]
  induction ha using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨k,rfl⟩ := hm
    exact diagonal_off K X r k i j he
  | zero => rfl
  | add p q _ _ hp hq => simp [hp,hq]
  | smul c p _ hp => simp [hp]

theorem span_commute (a b : Mat K X r)
    (ha : a ∈ Submodule.span K (Set.range (diagonal K X r)))
    (hb : b ∈ Submodule.span K (Set.range (diagonal K X r))) : ⁅a,b⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, span_diagonal K X r a ha, span_diagonal K X r b hb,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
  exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

theorem diagonal_commute (i j : Fin r) : ⁅diagonal K X r i,diagonal K X r j⁆ = 0 :=
  span_commute K X r _ _ (Submodule.subset_span ⟨i,rfl⟩) (Submodule.subset_span ⟨j,rfl⟩)

end Seaweed.Standard
