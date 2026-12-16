import IndexOne.LineEmbedSupport

/-!
# Embedding a type A seaweed in the doubled Levi

Discard entries outside the diagonal blocks of each row. If a product
term has both endpoints in a block of that row, its intermediate index
lies in the same block by the one-sided support condition. This gives
multiplicativity on pairs of seaweed matrices and hence bracket preservation.
-/

noncomputable section
namespace Seaweed.Standard.Line
open Family

variable (K : Type) [Field K] {r : ℕ}

theorem clip_eq (a : Row r) (M : Mat K .A r) {i j : V r} (h : linked a i j) :
    clip K a M i j = M i j := by simp [clip,h]

theorem clip_zero_of_unlinked (a : Row r) (M : Mat K .A r) {i j : V r} (h : ¬ linked a i j) :
    clip K a M i j = 0 := by simp [clip,h]

def clipLinear (a : Row r) : Mat K .A r →ₗ[K] Mat K .A r where
  toFun := clip K a
  map_add' x y := by
    ext i j
    by_cases h : linked a i j <;> simp [clip,h]
  map_smul' c x := by
    ext i j
    by_cases h : linked a i j <;> simp [clip,h]

theorem clip_atom (a : Row r) (i j : V r) [Decidable (linked a i j)] :
    clip K a (atom K i j) = if linked a i j then atom K i j else 0 := by
  ext u v
  change V r at u v
  by_cases h : u = i ∧ v = j
  · obtain ⟨rfl,rfl⟩ := h
    by_cases he : linked a u v <;> simp [clip,he]
  · have hz : atom K i j u v = 0 := by simp [atom, unit, size, Fin.val_inj, h]
    by_cases he : linked a i j <;> simp [clip,he,hz]

theorem clip_diag (a : Row r) (j : Fin r) : clip K a (diag K r j) = diag K r j := by
  classical
  have hone : clipLinear K a 1 = 1 := by
    ext i k
    change V r at i k
    by_cases h : i = k
    · subst k
      exact clip_eq K a 1 (linked.refl a i)
    · simp [clipLinear, clip, Matrix.one_apply, h]
  change clipLinear K a _ = _
  unfold diag
  rw [map_sub, map_smul, hone]
  exact congrArg (fun m => m - ((r+1 : ℕ) : K)⁻¹ • (1 : Mat K .A r))
    ((clip_atom K a j.castSucc j.castSucc).trans (if_pos (linked.refl _ _)))

variable [CharZero K] (p : Pair r)

theorem clip_mem (a : Row r) (x : Sea K p) :
    clip K a x.val ∈ algebra K .A r (a,a) := by
  classical
  have hx : x.val ∈ Submodule.span K (Set.range (basisVec K p)) := by
    rw [span_eq]
    exact x.property
  change clipLinear K a x.val ∈ _
  generalize x.val = m at hx ⊢
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s|s,rfl⟩ := h
    · change clip K a (diag K r s) ∈ _
      rw [clip_diag]
      change diag K r s ∈ (algebra K .A r (a,a)).toSubmodule
      rw [← span_eq]
      exact Submodule.subset_span ⟨.inl s,rfl⟩
    · change clip K a (atom K (ends p s).1 (ends p s).2) ∈ _
      rw [clip_atom]
      split
      · rename_i he
        rcases lt_or_gt_of_ne (ends_ne p s) with hlt | hgt
        · exact vec_mem K (a,a) (.inl ⟨_,hlt,he.1⟩)
        · exact vec_mem K (a,a) (.inr ⟨(ends p s).swap,hgt,he.2⟩)
      · exact LieSubalgebra.zero_mem _
  | zero => rw [map_zero]; exact LieSubalgebra.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact LieSubalgebra.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smul]; exact LieSubalgebra.smul_mem _ _ ha

private theorem inside_block {a : Row r} (ha : a = p.1 ∨ a = p.2)
    (x y : Sea K p) {i j k : V r} (h : linked a i j)
    (hx : x.val i k ≠ 0) (hy : y.val k j ≠ 0) : linked a i k ∧ linked a k j := by
  have mx := sea_support K p x hx
  have my := sea_support K p y hy
  rcases ha with rfl | rfl
  · exact ⟨⟨mx.1, my.1.trans h.2⟩, ⟨my.1, h.2.trans mx.1⟩⟩
  · exact ⟨⟨h.1.trans my.2, mx.2⟩, ⟨mx.2.trans h.1, my.2⟩⟩

theorem clip_mul {a : Row r} (ha : a = p.1 ∨ a = p.2) (x y : Sea K p) :
    clip K a (x.val * y.val) = clip K a x.val * clip K a y.val := by
  ext i j
  change V r at i j
  by_cases h : linked a i j
  · rw [clip_eq K a _ h, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hx : x.val i k = 0
    · simp [clip,hx]
    by_cases hy : y.val k j = 0
    · simp [clip,hy]
    obtain ⟨hl,hr⟩ := inside_block K p ha x y h hx hy
    rw [clip_eq K a _ hl, clip_eq K a _ hr]
  · rw [clip_zero_of_unlinked K a _ h, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hl : linked a i k
    · rw [clip_zero_of_unlinked K a y.val (fun hr => h (hl.trans hr)), mul_zero]
    · rw [clip_zero_of_unlinked K a _ hl, zero_mul]

theorem clip_lie {a : Row r} (ha : a = p.1 ∨ a = p.2) (x y : Sea K p) :
    clip K a ⁅x.val,y.val⁆ = ⁅clip K a x.val,clip K a y.val⁆ := by
  rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket]
  change clipLinear K a _ = _
  rw [map_sub]
  exact congrArg₂ (· - ·) (clip_mul K p ha x y) (clip_mul K p ha y x)

def embed : Sea K p →ₗ⁅K⁆ Both K p where
  toFun x := (⟨_,clip_mem K p p.1 x⟩,⟨_,clip_mem K p p.2 x⟩)
  map_add' x y := Prod.ext (Subtype.ext ((clipLinear K p.1).map_add x.val y.val))
    (Subtype.ext ((clipLinear K p.2).map_add x.val y.val))
  map_smul' c x := Prod.ext (Subtype.ext ((clipLinear K p.1).map_smul c x.val))
    (Subtype.ext ((clipLinear K p.2).map_smul c x.val))
  map_lie' {x y} := Prod.ext (Subtype.ext (clip_lie K p (.inl rfl) x y))
    (Subtype.ext (clip_lie K p (.inr rfl) x y))

@[simp] theorem embed_fst (x : Sea K p) : (embed K p x).1.val = clip K p.1 x.val := rfl
@[simp] theorem embed_snd (x : Sea K p) : (embed K p x).2.val = clip K p.2 x.val := rfl

theorem embed_injective : Function.Injective (embed K p) := by
  intro x y he
  apply Subtype.ext
  ext i j
  change V r at i j
  rcases le_total i j with h | h
  · have h₁ (z : Sea K p) : (embed K p z).1.val i j = z.val i j := by
      by_cases hz : z.val i j = 0
      · simp [clip,hz]
      exact clip_eq K p.1 _ ⟨(sea_support K p z hz).1, Link.backward h⟩
    rw [← h₁ x, ← h₁ y, he]
  · have h₂ (z : Sea K p) : (embed K p z).2.val i j = z.val i j := by
      by_cases hz : z.val i j = 0
      · simp [clip,hz]
      exact clip_eq K p.2 _ ⟨Link.backward h, (sea_support K p z hz).2⟩
    rw [← h₂ x, ← h₂ y, he]

end Seaweed.Standard.Line
