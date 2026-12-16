import IndexOne.BCRank
import IndexOne.DCuts
import IndexOne.DCrossRank
import IndexOne.CascadeForest

/-!
# The type D index test from signed cascade ranks

Every row is computed independently from arbitrary omitted-root indicators.
When both rows are short, the penultimate coordinate is a common pin.
Exactly one short row leads to the forest test with the largest even
initial interval of the tail pinned. Two full rows give the crossing test.
-/

namespace Seaweed.Classical
open RootBits Cascade Cert

variable {r : ℕ} {xs ys : List ℕ} {s t : Bool}

private theorem d_full_short (s : Bool) (hxpos : ∀ i ∈ xs, 0 < i) (hypos : ∀ i ∈ ys, 0 < i)
    (hx : xs.sum = r) (hy : ys.sum + 2 ≤ r) :
    IsCompl (span ℚ (incidence r xs (r-xs.sum - (r-xs.sum)%2) s))
      (span ℚ (incidence r ys (r-ys.sum - (r-ys.sum)%2) false)) ↔
    max xs.sum ys.sum = r ∧ 2 ≤ r - min xs.sum ys.sum ∧
      TypeD.reduce (r - min xs.sum ys.sum) r xs ys = true := by
  have hg : r - ys.sum = gap xs.sum ys.sum := by unfold gap; omega
  have hk : 2 ≤ r - ys.sum := by omega
  rw [show r-xs.sum - (r-xs.sum)%2 = 0 by omega,
    forest_iff ℚ s hx (by omega) (by omega),
    show min xs.sum ys.sum = ys.sum by omega, d_forest hxpos hypos (by omega) hg hk]
  simp [show max xs.sum ys.sum = r by omega,hk]

private theorem d_not_both_full (hr : 2 ≤ r)
    (hxpos : ∀ i ∈ xs, 0 < i) (hypos : ∀ i ∈ ys, 0 < i)
    (hx : xs.sum = r ∨ (xs.sum + 2 ≤ r ∧ s = false))
    (hy : ys.sum = r ∨ (ys.sum + 2 ≤ r ∧ t = false))
    (h : ¬ (xs.sum = r ∧ ys.sum = r)) :
    IsCompl (span ℚ (incidence r xs (r-xs.sum - (r-xs.sum)%2) s))
      (span ℚ (incidence r ys (r-ys.sum - (r-ys.sum)%2) t)) ↔
    max xs.sum ys.sum = r ∧ 2 ≤ r - min xs.sum ys.sum ∧
      TypeD.reduce (r - min xs.sum ys.sum) r xs ys = true := by
  rcases hx with hx|⟨hx,rfl⟩ <;> rcases hy with hy|⟨hy,rfl⟩
  · exact (h ⟨hx,hy⟩).elim
  · exact d_full_short s hxpos hypos hx hy
  · rw [isCompl_comm,max_comm,min_comm,JR.D_swap]
    exact d_full_short t hypos hxpos hy hx
  · exact iff_of_false (pin_overlap ⟨r-2,by omega⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
      (fun h => by omega)

private theorem d_shape_bits (hr : 2 ≤ r) (a : Composition (r+1)) :
    (blocks (dCuts (List.ofFn a))).sum = r ∨
    ((blocks (dCuts (List.ofFn a))).sum + 2 ≤ r ∧ dSign (List.ofFn a) = false) := by
  simpa using d_shape (u := List.ofFn a) (by simpa using hr)

/-- The two independent incidence rows have complementary spans precisely
for the type D crossing or one-short-row reduction test. -/
theorem d_rank {n : ℕ} (hn : 2 ≤ n) (p : TypeB.Pair n) :
    Cascade.idx ℚ (d n) p.1 p.2 = 0 ↔ TypeD.RootTest n p := by
  rw [idx_zero_iff, TypeD.RootTest, TypeD.single_cuts hn]
  by_cases h : (blocks (dCuts (List.ofFn p.1))).sum = n ∧
      (blocks (dCuts (List.ofFn p.2))).sum = n
  · unfold d
    rw [cross_iff p h.1 h.2 hn]
    simp [h.1,h.2]
  · have hc : ¬ TypeD.Cross n p := fun he => h (TypeD.cross_full he)
    rw [or_iff_right hc]
    exact d_not_both_full hn parts_pos parts_pos (d_shape_bits hn p.1) (d_shape_bits hn p.2) h

end Seaweed.Classical
