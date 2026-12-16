import IndexOne.StandardCenter

/-!
# Shared omitted roots force rejection

An accepted pair has no common true column. In the type D crossing
case, halving retains every possibly nonempty column except the two
complementary fork columns. In the other D case normalization is at most
a permutation of the final two columns. Thus a shared omission is rejected
in all four types, just as in the matrix Lie algebra.
-/
namespace Seaweed
namespace Family
open CutPair TypeD

private theorem aligned_clear (z : Columns) (h : (true,true) ∉ z) :
    (true,true) ∉ doubleCols z := by
  induction z with
  | nil => simp [doubleCols]
  | cons x z ih =>
    simp only [List.mem_cons,not_or] at h
    simp [doubleCols,h.1,ih h.2]

private theorem cross_clear {r : ℕ} {p : Pair r} (h : Cross r p) :
    (true,true) ∉ (columns r p).val := by
  obtain ⟨u,b,he,ha,ht⟩ := h
  have hu := aligned_clear _ (CutPair.no_common ht)
  rw [double_halve ha] at hu
  rw [he]
  cases b <;> simp [hu]

private theorem single_clear {r : ℕ} {p : Pair r} (h : Single r p) :
    (true,true) ∉ (columns r p).val := by
  have hr : 2 ≤ r := by have := h.2.1; omega
  let z := (columns r p).val
  have hz : (true,true) ∉ normalize z :=
    RootBits.no_common _ (fun _ _ hp hq eq => Cert.d_no_common h.2.2 hp hq eq)
  obtain ⟨u,a,b,e⟩ := Classical.ends_pair (show 2 ≤ z.length from hr.trans_eq (columns r p).property.symm)
  change (true,true) ∉ z
  rw [e]
  rw [e,TypeD.normalize,change_ends] at hz
  split at hz <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false,not_or] at hz ⊢ <;> tauto

/-- A simultaneous omission is impossible in a passing pair. -/
theorem test_no_common (X : Family) (r : ℕ) (p : Pair r) (ht : X.test r p) :
    (true,true) ∉ (columns r p).val := by
  have bc (h : RootBits.Test r p) : (true,true) ∉ (columns r p).val := by
    apply RootBits.no_common
    obtain ⟨h₁,h₂⟩ := RootBits.rows r p
    rw [h₁,h₂]
    exact fun _ _ hp hq eq => Cert.c_no_common h.2 hp hq eq
  cases X with
  | A => exact CutPair.no_common ((CutPair.index_iff r p).mp ht)
  | B | C => exact bc ht
  | D => exact Or.elim ht cross_clear single_clear

theorem reject_shared (X : Family) (r : ℕ) (p : Pair r)
    (h : ∃ i : Fin r, p.1 i = true ∧ p.2 i = true) : ¬ X.test r p := by
  obtain ⟨i,hi,hj⟩ := h
  intro ht
  apply test_no_common X r p ht
  change (true,true) ∈ (List.Vector.ofFn (fun j : Fin r => (p.1 j,p.2 j))).toList
  rw [List.Vector.toList_ofFn,List.mem_ofFn]
  exact ⟨i,Prod.ext hi hj⟩

theorem exec_reject_shared (X : Family) (r : ℕ) (p : Pair r)
    (h : ∃ i : Fin r, p.1 i = true ∧ p.2 i = true) : Exec.test X r p = false :=
  Bool.eq_false_iff.mpr (fun ht => reject_shared X r p h ((Exec.test_iff X r p).mp ht))

end Family

/-- Both the direct matrix criterion and the executable test reject
shared omissions. No Lie index formula is assumed. -/
theorem Standard.frobenius_iff_shared (K : Type) [Field K] (X : Family) (r : ℕ)
    (p : Family.Pair r) (h : ∃ i : Fin r, p.1 i = true ∧ p.2 i = true) :
    Family.frobenius (Standard.family K) X r p ↔ Exec.test X r p = true := by
  rw [Exec.test_iff]
  refine iff_of_false ?_ (Family.reject_shared X r p h)
  obtain ⟨i,hi,hj⟩ := h
  exact Standard.not_frobenius_of_shared K X (p := p) hi hj

end Seaweed
