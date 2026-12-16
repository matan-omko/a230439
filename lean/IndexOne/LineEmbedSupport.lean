import IndexOne.LineDoubleBase

/-!
# Support and trace in the block coordinates

A nonzero entry in the upper triangle uses an uncut interval of
the first row. Below the diagonal it uses the second row. The
single-row Levi is the special case where these two tests agree.
-/

namespace Seaweed.Standard.Line
open Family Module

variable {r : ℕ}

theorem Link.backward {a : Row r} {i j : V r} (h : i ≤ j) : Link a j i :=
  fun _ hj hi => False.elim (not_lt_of_ge (le_trans (show i.val ≤ j.val from h) hj) hi)

theorem Link.trans {a : Row r} {i j k : V r} (h : Link a i j) (g : Link a j k) :
    Link a i k := by
  intro t hit htk
  rcases lt_or_ge t.val j.val with ht | ht
  · exact h t hit ht
  · exact g t ht htk

theorem linked.refl (a : Row r) (i : V r) : linked a i i :=
  ⟨Link.backward le_rfl, Link.backward le_rfl⟩

theorem linked.symm {a : Row r} {i j : V r} (h : linked a i j) : linked a j i := ⟨h.2,h.1⟩

theorem linked.trans {a : Row r} {i j k : V r} (h : linked a i j) (g : linked a j k) :
    linked a i k := ⟨h.1.trans g.1, g.2.trans h.2⟩

theorem ends_link (p : Pair r) (s : Signed p) :
    Link p.1 (ends p s).1 (ends p s).2 ∧ Link p.2 (ends p s).2 (ends p s).1 := by
  cases s with
  | inl e => exact ⟨e.property.2, Link.backward e.property.1.le⟩
  | inr e => exact ⟨Link.backward e.property.1.le, e.property.2⟩

variable (K : Type) [Field K]

private theorem atom_entry (a b i j : V r) :
    atom K i j a b = if a = i ∧ b = j then 1 else 0 := by
  simp [atom, unit, size, Fin.val_inj]

theorem trace_atom (i j : V r) : Matrix.trace (atom K i j) = if i = j then 1 else 0 := by
  change (∑ k : V r, atom K i j k k) = _
  simp [atom_entry, ite_and]

variable [CharZero K]

theorem sea_support (p : Pair r) (x : Sea K p) {i j : V r} (h : x.val i j ≠ 0) :
    Link p.1 i j ∧ Link p.2 j i := by
  by_contra hn
  apply h
  have hx : x.val ∈ Submodule.span K (Set.range (basisVec K p)) := by
    rw [span_eq]
    exact x.property
  generalize x.val = m at hx ⊢
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s|s,rfl⟩ := h
    · have hij : i ≠ j := fun he => by
        subst j
        exact hn ⟨Link.backward le_rfl, Link.backward le_rfl⟩
      have he : ¬ (i = s.castSucc ∧ j = s.castSucc) := fun ⟨hi,hj⟩ => hij (hi.trans hj.symm)
      change diag K r s i j = 0
      simp only [diag, Matrix.sub_apply, atom_entry, Matrix.smul_apply, Matrix.one_apply,
        if_neg he, if_neg hij, smul_zero, sub_zero]
    · change vec K p s i j = 0
      rw [vec, atom_entry, if_neg]
      rintro ⟨rfl,rfl⟩
      exact hn (ends_link p s)
  | zero => rfl
  | add _ _ _ _ ha hb => rw [Matrix.add_apply, ha, hb, add_zero]
  | smul _ _ _ ha => rw [Matrix.smul_apply, ha, smul_zero]

theorem levi_support (a : Row r) (x : Levi K a) {i j : V r} (h : x.val i j ≠ 0) :
    linked a i j := sea_support K (a,a) x h

theorem trace_sea_zero (p : Pair r) (x : Sea K p) : Matrix.trace x.val = 0 := by
  have hx : x.val ∈ Submodule.span K (Set.range (basisVec K p)) := by
    rw [span_eq]
    exact x.property
  generalize x.val = m at hx ⊢
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s|s,rfl⟩ := h
    · change Matrix.trace (diag K r s) = 0
      have hn : ((r+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      rw [diag, Matrix.trace_sub, trace_atom, if_pos rfl, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, size, smul_eq_mul, inv_mul_cancel₀ hn, sub_self]
    · change Matrix.trace (vec K p s) = 0
      rw [vec, trace_atom, if_neg (ends_ne p s)]
  | zero => rw [Matrix.trace_zero]
  | add _ _ _ _ ha hb => rw [Matrix.trace_add, ha, hb, add_zero]
  | smul _ _ _ ha => rw [Matrix.trace_smul, ha, smul_zero]

end Seaweed.Standard.Line
