import IndexOne.MaskBridge

/-!
# Restricted path counts by invariant masks

The length n counts internal gaps, so each mask lives on n+1 vertices.
The filter on the right can impose arbitrary boundary and irreducibility
conditions without testing connectivity.
-/
namespace Seaweed.MaskBridge
open Finset
open scoped Classical

/-- Read the two cut indicators from a word with no common cut. -/
def rows {n : ℕ} (w : List.Vector Letter n) :
    Composition (n+1) × Composition (n+1) :=
  (CutPair.columns n).symm ⟨w.val.map CutPair.encode, by rw [List.length_map,w.property]⟩

theorem path_iff_rows {n : ℕ} (w : List.Vector Letter n) :
    Path w.val ↔ IndexOne (n := n+1) (rows w).1 (rows w).2 := by
  rw [CutPair.index_iff,rows,Equiv.apply_symm_apply]
  exact (transitive_iff_path w.val).symm.trans (CutPair.trans_encode w.val).symm

/-- Inclusion-exclusion only over words satisfying the specified predicate. -/
noncomputable def restricted (P : Word → Prop) (n : ℕ) : ℤ :=
  ∑ w ∈ (univ : Finset (List.Vector Letter n)).filter (fun w => P w.val),
    ∑ s ∈ (masks (n+1)).powerset, (-1 : ℤ) ^ s.card *
      (if ∀ m ∈ s, m ∘ row (rows w).1 = m ∘ row (rows w).2 then 1 else 0)

theorem restricted_formula (P : Word → Prop) (n : ℕ) :
    (count (fun w => Path w ∧ P w) n : ℤ) = restricted P n := by
  let e : {w : Word // w.length = n ∧ Path w ∧ P w} ≃
      {w : List.Vector Letter n // Path w.val ∧ P w.val} :=
    { toFun := fun w => ⟨⟨w.val,w.property.1⟩,w.property.2⟩
      invFun := fun w => ⟨w.val.val,w.val.property,w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold count restricted
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_boole,sum_filter]
  apply sum_congr rfl
  intro w _
  rw [← test,← path_iff_rows]
  by_cases h : P w.val <;> simp [h]

theorem restricted_G (n : ℕ) : (G n : ℤ) = restricted Irred n :=
  restricted_formula Irred n

theorem restricted_E (n : ℕ) :
    (E n : ℤ) = restricted (fun w => Irred w ∧ Starts true w) n :=
  restricted_formula _ n

theorem restricted_M (n : ℕ) :
    (M n : ℤ) = restricted (fun w => Irred w ∧ Starts true w ∧ ∃ b, Ends b w) n :=
  restricted_formula _ n

end Seaweed.MaskBridge
