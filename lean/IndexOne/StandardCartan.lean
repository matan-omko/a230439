import IndexOne.StandardCartanBase

/-!
# The all-omitted pair of simple-root masks

These actual matrix Lie algebras are abelian of dimension r. Their index
equals the combinatorial formula without invoking any general Lie index theorem.
-/

namespace Seaweed.Standard
open Module Family
noncomputable section

variable (K : Type) [Field K] (X : Family) (r : ℕ)

/-- With all roots omitted the diagonal span is already closed under brackets. -/
theorem cartan_span :
    (algebra K X r (fun _ => true, fun _ => true)).toSubmodule =
      Submodule.span K (Set.range (diagonal K X r)) := by
  let S := Submodule.span K (Set.range (diagonal K X r))
  let T : LieSubalgebra K (Mat K X r) :=
    { toSubmodule := S
      lie_mem' := fun {a b} ha hb => by
        rw [span_commute K X r a b ha hb]
        exact S.zero_mem }
  apply le_antisymm
  · suffices h : algebra K X r (fun _ => true, fun _ => true) ≤ T from h
    apply LieSubalgebra.lieSpan_le.mpr
    intro a ha
    have hm : a ∈ Set.range (diagonal K X r) := by simpa [generators] using ha
    exact Submodule.subset_span hm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact diagonal_mem K X r _ i

theorem cartan_abelian (a b : algebra K X r (fun _ => true, fun _ => true)) :
    ⁅a,b⁆ = 0 := by
  apply Subtype.ext
  apply span_commute K X r a.val b.val
  · rw [← cartan_span]; exact a.property
  · rw [← cartan_span]; exact b.property

/-- Every functional on the all-omitted algebra has the whole algebra as stabilizer. -/
theorem cartan_stabilizer (f : Dual K (algebra K X r (fun _ => true, fun _ => true))) :
    Kirillov.stabilizer f = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro a
  apply Kirillov.mem_stabilizer.mpr
  intro b
  rw [cartan_abelian, map_zero]

theorem index_cartan :
    Family.lieIndex (family K) X r (fun _ => true, fun _ => true) = r := by
  rw [index_realization]
  obtain ⟨f,hf⟩ := Kirillov.index_attained K (algebra K X r (fun _ => true, fun _ => true))
  rw [← hf,cartan_stabilizer,finrank_top]
  change finrank K (algebra K X r (fun _ => true, fun _ => true)).toSubmodule = r
  rw [cartan_span, diagonal_dim]

/-- Identical rows have classical index r, independently of the dimension
of their common root span. -/
theorem index_same (a : Composition (r+1)) : Family.index K X r (a,a) = r := by
  unfold Family.index
  dsimp only
  rw [sup_idem]
  omega

theorem cartan_eq :
    Family.lieIndex (family K) X r (fun _ => true, fun _ => true) =
      Family.index K X r (fun _ => true, fun _ => true) := by
  rw [index_cartan,index_same]

end
end Seaweed.Standard
