import IndexOne.StandardCartanBase

/-!
# Independence of the matrix generators before taking Lie brackets

Each positive generator has a distinguished upper entry in column i+1.
At the last fork of type D that entry lies one row higher than usual.
No other positive generator contributes to this entry. Transposition
gives the corresponding negative entries.
-/
noncomputable section
namespace Seaweed.Standard
open Module Family Matrix

namespace Entries
variable (K : Type) [Field K] (X : Family) (r : ℕ)

def row (i : Fin r) : Fin (size X r) :=
  ⟨if X = .D ∧ i.val + 1 = r then r-2 else i.val,
    by split <;> cases X <;> simp [size] <;> omega⟩

def col (i : Fin r) : Fin (size X r) :=
  ⟨i.val + 1, by cases X <;> simp [size] <;> omega⟩

variable (hr : X.startsAt ≤ r)

theorem lt_col (i : Fin r) : row X r i < col X r i := by
  change (if X = .D ∧ i.val + 1 = r then r-2 else i.val) < i.val + 1
  split <;> omega

include hr in
theorem upper (i : Fin r) (a b : Fin (size X r)) (h : b ≤ a) :
    positive K X r i a b = 0 := by
  cases X <;> simp only [startsAt] at hr <;>
    simp (disch := omega) [positive, unit, mirror, size, if_neg] <;>
    split_ifs <;> simp (disch := omega) [if_neg]

include hr in
theorem entry (i j : Fin r) :
    positive K X r j (row X r i) (col X r i) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    by_cases he : i.val+1 = r <;> cases X <;> simp only [startsAt] at hr <;>
      simp (disch := omega) [positive, unit, row, col, mirror, size, he, if_pos, if_neg]
  · rw [if_neg h]
    by_cases hj : j.val+1 = r <;> cases X <;>
      simp only [startsAt] at hr <;>
      simp (disch := omega) [positive, unit, col, mirror, size, hj, if_neg]

variable (p : Pair r)

abbrev Tag := Fin r ⊕ {i : Fin r // p.1 i = false} ⊕ {i : Fin r // p.2 i = false}

def vector : Tag r p → Mat K X r
  | .inl i => diagonal K X r i
  | .inr (.inl i) => positive K X r i.val
  | .inr (.inr i) => (positive K X r i.val)ᵀ

def pos : Tag r p → Fin (size X r) × Fin (size X r)
  | .inl i => (pivot X r i, pivot X r i)
  | .inr (.inl i) => (row X r i, col X r i)
  | .inr (.inr i) => (col X r i, row X r i)

include hr in
theorem kronecker (i j : Tag r p) :
    vector K X r p j (pos X r p i).1 (pos X r p i).2 = if i = j then 1 else 0 := by
  rcases i with i|i|i <;> rcases j with j|j|j
  · simp [vector, pos, diagonal_pivot]
  · exact upper K X r hr j _ _ le_rfl
  · exact upper K X r hr j _ _ le_rfl
  · exact diagonal_off K X r j _ _ (lt_col X r i).ne
  · simp [vector, pos, entry K X r hr, Subtype.val_inj]
  · exact upper K X r hr j _ _ (lt_col X r i).le
  · exact diagonal_off K X r j _ _ (lt_col X r i).ne'
  · exact upper K X r hr j _ _ (lt_col X r i).le
  · simp [vector, pos, entry K X r hr, Subtype.val_inj]

include hr in
theorem independent : LinearIndependent K (vector K X r p) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h := congrArg (fun m : Mat K X r => m (pos X r p i).1 (pos X r p i).2) hc
  simpa [Matrix.sum_apply, Matrix.smul_apply, kronecker K X r hr] using h

theorem range_vector : Set.range (vector K X r p) = generators K X r p := by
  ext m
  constructor
  · rintro ⟨i|i|i, rfl⟩
    · exact .inl (.inl ⟨i, rfl⟩)
    · exact .inl (.inr ⟨i.val, i.property, rfl⟩)
    · exact .inr ⟨i.val, i.property, rfl⟩
  · rintro ((⟨i,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr (.inl ⟨i,hi⟩), rfl⟩
    · exact ⟨.inr (.inr ⟨i,hi⟩), rfl⟩

end Entries

variable (K : Type) [Field K] (X : Family) (r : ℕ) (hr : X.startsAt ≤ r) (p : Pair r)

include hr in
theorem dim_generator_span :
    finrank K (Submodule.span K (generators K X r p)) =
      r + Fintype.card {i : Fin r // p.1 i = false} + Fintype.card {i : Fin r // p.2 i = false} := by
  rw [← Entries.range_vector, finrank_span_eq_card (Entries.independent K X r hr p)]
  simp [Entries.Tag, Nat.add_assoc]

include hr in
theorem dim_generators_le :
    r + Fintype.card {i : Fin r // p.1 i = false} + Fintype.card {i : Fin r // p.2 i = false} ≤
      finrank K ↥(algebra K X r p) := by
  rw [← dim_generator_span K X r hr p]
  exact Submodule.finrank_mono (t := (algebra K X r p).toSubmodule)
    (Submodule.span_le.mpr (fun _ hx => LieSubalgebra.subset_lieSpan hx))

end Seaweed.Standard
