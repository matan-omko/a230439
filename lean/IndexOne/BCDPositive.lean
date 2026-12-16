import IndexOne.BCDLayerBase

/-!
# A positive integer grading from the order of the layers

Starting at the last level, introduce one coefficient at a time. Each new
coefficient can be chosen large enough to dominate all earlier contributions
in its own layer, without changing the values already made positive.
-/
namespace Seaweed.Standard.Fold

theorem positive_sum {I J : Type} [Fintype I] [Fintype J] (b : I → J → ℤ)
    (lvl : I → ℕ) (owner : J → I) (good : ∀ j, 0 < b (owner j) j)
    (early : ∀ i j, lvl i ≤ lvl (owner j) → i ≠ owner j → b i j = 0) :
    ∃ c : I → ℤ, ∀ j, 0 < ∑ i, c i * b i j := by
  classical
  suffices h : ∀ s : Finset I, ∃ c : I → ℤ, ∀ j, owner j ∈ s →
      0 < ∑ i ∈ s, c i * b i j by
    obtain ⟨c,hc⟩ := h Finset.univ
    exact ⟨c,fun j => hc j (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image s lvl hs
      obtain ⟨c,hc⟩ := ih (s.erase m) (Finset.erase_ssubset hm)
      let v (j : J) := ∑ i ∈ s.erase m, c i * b i j
      let N := 1 + ∑ j, |v j|
      let C (i : I) := if i = m then N else c i
      refine ⟨C,fun j hj => ?_⟩
      have he : ∑ i ∈ s, C i * b i j = v j + N * b m j := by
        rw [← Finset.sum_erase_add _ _ hm]
        congr 1
        · exact Finset.sum_congr rfl fun i hi => by
            rw [show C i = c i from if_neg (Finset.mem_erase.mp hi).1]
        · simp [C]
      rw [he]
      by_cases h : m = owner j
      · have hl : |v j| ≤ ∑ k, |v k| :=
          Finset.single_le_sum (f := fun k => |v k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        have hn : |v j| < N := by unfold N; omega
        have hb : 1 ≤ b m j := by rw [h]; exact good j
        have hx : N ≤ N * b m j := by
          simpa using mul_le_mul_of_nonneg_left hb (le_trans (abs_nonneg _) hn.le)
        have := neg_le_abs (v j)
        omega
      · rw [early m j (hmin _ hj) h,mul_zero,add_zero]
        exact hc j (Finset.mem_erase.mpr ⟨Ne.symm h,hj⟩)
    · exact ⟨fun _ => 0,fun _ hj => (hs ⟨_,hj⟩).elim⟩

end Seaweed.Standard.Fold
