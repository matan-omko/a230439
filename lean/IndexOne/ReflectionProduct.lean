import IndexOne.WeylDefect
import IndexOne.ReflectionProductBase

/-!
# Products of orthogonal rank-one reflections

Each listed vector is negated by its own factor and fixed by every
other factor. All factors fix the orthogonal complement. Thus the
product in any order is the subspace reflection, including for an
empty family.
-/

namespace Seaweed.Weyl
open Module

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
    {ι : Type*} {P : H ≃ₗ[K] Dual K H} {U : Submodule K H}
    {v : ι → H} {α : ι → Dual K H}

/-- Orthogonal generators with the coroot normalization.
The normalization forces nonzero vectors in characteristic different from two. -/
structure Frame (P : H ≃ₗ[K] Dual K H) (U : Submodule K H)
    (v : ι → H) (α : ι → Dual K H) : Prop where
  span_eq : Submodule.span K (Set.range v) = U
  orthogonal : ∀ i j, i ≠ j → P (v i) (v j) = 0
  paired : ∀ i, ∃ c : K, α i = c • P (v i)
  norm : ∀ i, α i (v i) = 2

namespace Frame
variable (h : Frame P U v α)
include h

theorem generator_mem (i : ι) : v i ∈ U := by
  rw [← h.span_eq]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem other {i j : ι} (hij : i ≠ j) : α i (v j) = 0 := by
  obtain ⟨c, hc⟩ := h.paired i
  rw [hc, LinearMap.smul_apply, h.orthogonal i j hij, smul_zero]

theorem on_generator (l : List ι) (hl : l.Nodup) (j : ι) [DecidableEq ι] :
    (l.map fun i => simple (v i) (α i)).prod (v j) =
      if j ∈ l then -(v j) else v j := by
  classical
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, End.mul_apply, ih hn]
    by_cases e : i = j
    · subst j
      simp [hi, h.norm, two_smul, sub_add_eq_sub_sub]
    · have hji := Ne.symm e
      by_cases hj : j ∈ l <;> simp [hji, hj, h.other e]

theorem on_span (l : List ι) (hl : l.Nodup) (hall : ∀ j, j ∈ l) {x : H} (hx : x ∈ U) :
    (l.map fun i => simple (v i) (α i)).prod x = -x := by
  classical
  rw [← h.span_eq] at hx
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [h.on_generator l hl j, if_pos (hall j)]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, neg_add]
  | smul _ _ _ ih => rw [map_smul, ih, smul_neg]

variable (hs : ∀ x y, P x y = P y x)
include hs

theorem on_orth (l : List ι) {x : H} (hx : x ∈ orth P U) :
    (l.map fun i => simple (v i) (α i)).prod x = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨c, hc⟩ := h.paired i
    rw [List.map_cons, List.prod_cons, End.mul_apply, ih, simple_apply, hc,
      LinearMap.smul_apply, hs, (Submodule.mem_dualAnnihilator (P x)).mp hx _ (h.generator_mem i),
      smul_zero, zero_smul, sub_zero]

theorem product (hU : IsCompl U (orth P U)) (l : List ι)
    (hl : l.Nodup) (hall : ∀ j, j ∈ l) :
    (l.map fun i => simple (v i) (α i)).prod = reflection P hU := by
  apply LinearMap.ext
  intro x
  have e : x = proj P hU x + (x - proj P hU x) := (add_sub_cancel _ _).symm
  conv_lhs => rw [e]
  rw [map_add, h.on_span l hl hall (proj_mem P hU x), h.on_orth hs l (sub_proj_mem P hU x),
    reflection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    two_smul, sub_add_eq_sub_sub, neg_add_eq_sub]

theorem product_univ [Fintype ι] (hU : IsCompl U (orth P U)) :
    (Finset.univ.toList.map fun i => simple (v i) (α i)).prod = reflection P hU :=
  h.product hs hU _ (Finset.nodup_toList _) (by simp)

theorem isCompl [Fintype ι] [FiniteDimensional K H] [NeZero (2 : K)] :
    IsCompl U (orth P U) := by
  have hd : Disjoint U (orth P U) := by
    apply Submodule.disjoint_def.mpr
    intro x hx ho
    have he := h.on_span Finset.univ.toList (Finset.nodup_toList _) (by simp) hx
    rw [h.on_orth hs _ ho] at he
    have hz : (2 : K) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
    exact (smul_eq_zero.mp hz).resolve_left (NeZero.ne _)
  refine ⟨hd, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U (orth P U)
  rw [Submodule.finrank_eq_zero.mpr (disjoint_iff.mp hd), Nat.add_zero, dim_orth] at hdim
  exact hdim

end Frame
end Seaweed.Weyl
