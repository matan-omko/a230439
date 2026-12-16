import IndexOne.StandardCartanBase

/-!
# Simple weights on the diagonal Cartan of the standard matrix model

Each simple root acts through one weight, even when its matrix has
two entries. The second entry uses the reversed, negated half of the
diagonal. This also handles the fork at the end of type D.
-/

noncomputable section
namespace Seaweed.Standard
open Family Module Matrix

variable {K : Type} [Field K] {X : Family} {r : ℕ}

abbrev cartanSpan (K : Type) [Field K] (X : Family) (r : ℕ) :=
  Submodule.span K (Set.range (diagonal K X r))

/-- The diagonal entry at a natural index, extended by zero. -/
def diagCoord (K : Type) [Field K] (X : Family) (r i : ℕ) : Dual K (Mat K X r) :=
  if h : i < size X r then Matrix.entryLinearMap K K ⟨i,h⟩ ⟨i,h⟩ else 0

@[simp] theorem diagCoord_val (M : Mat K X r) (a : Fin (size X r)) :
    diagCoord K X r a M = M a a := by
  rw [diagCoord, dif_pos a.isLt]
  rfl

theorem cartan_transpose {M : Mat K X r} (hM : M ∈ cartanSpan K X r) : Mᵀ = M := by
  simpa only [← span_diagonal K X r M hM] using Matrix.diagonal_transpose (fun a => M a a)

theorem cartan_lie_unit {M : Mat K X r} (hM : M ∈ cartanSpan K X r) (i j : ℕ) :
    ⁅M, unit K X r i j⁆ = (diagCoord K X r i M - diagCoord K X r j M) • unit K X r i j := by
  have hl (N : Mat K X r) (a b : Fin (size X r)) : (M * N) a b = M a a * N a b := by
    simpa only [← span_diagonal K X r M hM] using Matrix.diagonal_mul (fun a => M a a) N a b
  have hr (N : Mat K X r) (a b : Fin (size X r)) : (N * M) a b = N a b * M b b := by
    simpa only [← span_diagonal K X r M hM] using Matrix.mul_diagonal (fun a => M a a) N a b
  ext a b
  rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, hl, hr, Matrix.smul_apply]
  by_cases e : a.val = i ∧ b.val = j
  · obtain ⟨rfl,rfl⟩ := e
    simp [unit]
  · simp [unit, e]

private theorem diagCoord_unit {n : ℕ} (hn : n < size X r) (i : ℕ) :
    diagCoord K X r n (unit K X r i i) = if n = i then 1 else 0 := by
  rw [diagCoord, dif_pos hn]
  change unit K X r i i ⟨n,hn⟩ ⟨n,hn⟩ = _
  simp [unit]

theorem cartan_mirror {M : Mat K X r} (hM : M ∈ cartanSpan K X r) (hX : X ≠ .A)
    {n : ℕ} (hn : n < size X r) :
    diagCoord K X r (mirror X r n) M = -diagCoord K X r n M := by
  induction hM using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    have hi : i.val < size X r := by cases X <;> simp [size] <;> omega
    have hm : mirror X r n < size X r := by unfold mirror; omega
    have e₁ : mirror X r n = i.val ↔ n = mirror X r i := by unfold mirror; omega
    have e₂ : mirror X r n = mirror X r i ↔ n = i.val := by unfold mirror; omega
    simp only [diagonal, if_neg hX, map_sub, diagCoord_unit hn, diagCoord_unit hm, e₁, e₂,
      neg_sub]
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb, neg_add]
  | smul _ _ _ ha => rw [map_smul, map_smul, ha, smul_neg]

/-- The simple-root weight in the concrete matrix coordinates. -/
def weight (K : Type) [Field K] (X : Family) (r : ℕ) (i : Fin r) : Dual K (Mat K X r) :=
  let d := diagCoord K X r
  if X = .C ∧ i.val+1 = r then d i - d (mirror X r i)
  else if X = .D ∧ i.val+1 = r then d (r-2) - d (mirror X r i)
  else d i - d (i.val+1)

theorem cartan_lie_positive {M : Mat K X r} (hM : M ∈ cartanSpan K X r) (i : Fin r) :
    ⁅M, positive K X r i⁆ = weight K X r i M • positive K X r i := by
  have hi : i.val < size X r := by cases X <;> simp [size] <;> omega
  have hj : i.val + 1 < size X r := by cases X <;> simp [size] <;> omega
  have hk : r - 2 < size X r := by cases X <;> simp [size] <;> omega
  by_cases hA : X = .A
  · subst X
    simp [positive, weight, cartan_lie_unit hM]
  by_cases hC : X = .C ∧ i.val+1 = r
  · simp only [positive, weight, if_neg hA, if_pos hC, cartan_lie_unit hM, LinearMap.sub_apply]
  by_cases hD : X = .D ∧ i.val+1 = r
  · simp only [positive, weight, if_neg hA, if_neg hC, if_pos hD, lie_sub, cartan_lie_unit hM,
      smul_sub, LinearMap.sub_apply, cartan_mirror hM hA hi, cartan_mirror hM hA hk,
      sub_neg_eq_add]
    rw [add_comm (diagCoord K X r i M)]
  · simp only [positive, weight, if_neg hA, if_neg hC, if_neg hD, lie_sub, cartan_lie_unit hM,
      smul_sub, LinearMap.sub_apply, cartan_mirror hM hA hi, cartan_mirror hM hA hj,
      neg_sub_neg]

theorem cartan_lie_negative {M : Mat K X r} (hM : M ∈ cartanSpan K X r) (i : Fin r) :
    ⁅M, (positive K X r i)ᵀ⁆ = -weight K X r i M • (positive K X r i)ᵀ := by
  have h := congrArg Matrix.transpose (cartan_lie_positive hM i)
  rw [LieRing.of_associative_ring_bracket, transpose_sub, transpose_mul, transpose_mul,
    cartan_transpose hM, transpose_smul] at h
  rw [LieRing.of_associative_ring_bracket, neg_smul, ← h, neg_sub]

end Seaweed.Standard
