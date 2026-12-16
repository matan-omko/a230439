import IndexOne.LineBase
import IndexOne.StandardCenterWeights
import IndexOne.StandardSimplePos

/-!
# Type A matrix seaweeds are spanned by intervals

Consecutive matrix units generate each uncut interval by successive
brackets. Conversely the allowed directed intervals compose: an upward
crossing must be supported by one of the two constituent intervals, and
the same holds downward. The bracket of opposite intervals is diagonal.
-/

noncomputable section
namespace Seaweed.Standard.Line
open Family Module
open scoped Matrix

variable (K : Type) [Field K] {r : ℕ}

/-- Extend the traceless diagonal convention to the final vertex. -/
private def normalized (i : V r) : Mat K .A r :=
  atom K i i - ((r+1 : ℕ) : K)⁻¹ • (1 : Mat K .A r)

private theorem sum_atom (r : ℕ) : (∑ i : V r, atom K i i) = 1 := by
  ext a b
  change V r at a b
  by_cases hab : a = b
  · subst b
    simp [Matrix.sum_apply, atom, unit, Fin.val_inj]
  · have hd (i : V r) : ¬ (a.val = i.val ∧ b.val = i.val) :=
      fun ⟨h₁,h₂⟩ => hab (Fin.ext (h₁.trans h₂.symm))
    simp [Matrix.sum_apply, atom, unit, hd, Matrix.one_apply, hab]

private theorem diff_diagonal (i j : V r) :
    atom K i i - atom K j j = normalized K i - normalized K j := by
  rw [normalized, normalized, sub_sub_sub_cancel_right]

section Diagonal
variable [CharZero K]

private theorem normalized_mem (i : V r) :
    normalized K i ∈ Submodule.span K (Set.range (diag K r)) := by
  have h (i : Fin r) : normalized K i.castSucc ∈ Submodule.span K (Set.range (diag K r)) :=
    Submodule.subset_span ⟨i,rfl⟩
  refine Fin.lastCases ?_ h i
  have he : (∑ j : V r, normalized K j) = 0 := by
    have hn : ((r+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    unfold normalized
    rw [Finset.sum_sub_distrib, sum_atom, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hn,
      one_smul, sub_self]
  rw [Fin.sum_univ_castSucc, add_comm] at he
  rw [eq_neg_iff_add_eq_zero.mpr he]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ (fun j _ => h j))

theorem diag_span (r : ℕ) :
    Submodule.span K (Set.range (diag K r)) = cartanSpan K .A r := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change atom K i.castSucc i.castSucc - atom K (Fin.last r) (Fin.last r) ∈ _
    rw [diff_diagonal]
    exact Submodule.sub_mem _ (normalized_mem K _) (normalized_mem K _)
  · rw [show finrank K (cartanSpan K .A r) = r from diagonal_dim K .A r]
    simpa only [Fintype.card_fin] using finrank_range_le_card (R := K) (diag K r)

end Diagonal

private theorem mul_atoms (i j k l : V r) :
    atom K i j * atom K k l = if j = k then atom K i l else 0 := by
  have hj : j.val < size .A r := j.isLt
  simp only [atom, unit_mul_unit, hj, and_true, Fin.val_inj]

private theorem pos_atom (i : Fin r) : positive K .A r i = atom K i.castSucc i.succ := by
  simp [positive, atom]

private theorem neg_atom (i : Fin r) :
    (positive K .A r i)ᵀ = atom K i.succ i.castSucc := by
  rw [pos_atom]
  exact unit_transpose K .A r _ _

variable (p : Pair r)

private theorem step_bracket (i j k : V r) (h : i ≠ k) :
    ⁅atom K i j, atom K j k⁆ = atom K i k := by
  rw [LieRing.of_associative_ring_bracket, mul_atoms, mul_atoms, if_pos rfl,
    if_neg h.symm, sub_zero]

private theorem generate_segment (n : ℕ) (i j : V r) (hij : i < j) (hn : j.val ≤ i.val + n) :
    (Link p.1 i j → atom K i j ∈ algebra K .A r p) ∧
    (Link p.2 i j → atom K j i ∈ algebra K .A r p) := by
  change i.val < j.val at hij
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hne : i ≠ j := fun e => hij.ne (congrArg Fin.val e)
    let k : Fin r := ⟨i.val,by omega⟩
    have hi : k.castSucc = i := rfl
    have hp (h : p.1 k = false) : atom K i k.succ ∈ algebra K .A r p := by
      rw [← hi, ← pos_atom]
      exact positive_mem K .A r p k h
    have hm (h : p.2 k = false) : atom K k.succ i ∈ algebra K .A r p := by
      rw [← hi, ← neg_atom]
      exact negative_mem K .A r p k h
    have hfirst {a : Row r} (h : Link a i j) : a k = false :=
      h k le_rfl hij
    by_cases e : k.succ = j
    · exact ⟨fun h => e ▸ hp (hfirst h), fun h => e ▸ hm (hfirst h)⟩
    have h₁ : k.succ.val = i.val+1 := rfl
    have rest {a : Row r} (h : Link a i j) : Link a k.succ j :=
      fun l hkl hlj => h l (by omega) hlj
    have hlt : k.succ.val < j.val := lt_of_le_of_ne (by omega) (fun e' => e (Fin.ext e'))
    obtain ⟨hpos,hneg⟩ := ih k.succ (by omega) hlt
    constructor
    · intro h
      rw [← step_bracket K i k.succ j hne]
      exact (algebra K .A r p).lie_mem (hp (hfirst h)) (hpos (rest h))
    · intro h
      rw [← step_bracket K j k.succ i hne.symm]
      exact (algebra K .A r p).lie_mem (hneg (rest h)) (hm (hfirst h))

theorem vec_mem (s : Signed p) : vec K p s ∈ algebra K .A r p := by
  cases s with
  | inl e => exact (generate_segment K p (r+1) _ _ e.property.1 (by omega)).1 e.property.2
  | inr e => exact (generate_segment K p (r+1) _ _ e.property.1 (by omega)).2 e.property.2

private def allowed (i j : V r) := Link p.1 i j ∧ Link p.2 j i

private theorem link_comp {a : Row r} {i j k : V r} (h : Link a i j) (g : Link a j k) :
    Link a i k := by
  intro l hil hlk
  rcases lt_or_ge l.val j.val with hlj | hjl
  · exact h l hil hlj
  · exact g l hjl hlk

private theorem compose_allowed {i j k : V r} (h : allowed p i j) (g : allowed p j k) :
    allowed p i k := ⟨link_comp h.1 g.1, link_comp g.2 h.2⟩

private theorem backward {a : Row r} {i j : V r} (h : i < j) : Link a j i := by
  intro l hj hl
  exact False.elim (not_lt_of_ge (le_trans (show i.val ≤ j.val from h.le) hj) hl)

private theorem allowed_ends (s : Signed p) : allowed p (ends p s).1 (ends p s).2 := by
  cases s with
  | inl e => exact ⟨e.property.2, backward e.property.1⟩
  | inr e => exact ⟨backward e.property.1, e.property.2⟩

private abbrev S := Submodule.span K (Set.range (basisVec K p))

private theorem allowed_mem {i j : V r} (h : allowed p i j) (hne : i ≠ j) :
    atom K i j ∈ S K p := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact Submodule.subset_span ⟨.inr (.inl ⟨(i,j),hij,h.1⟩),rfl⟩
  · exact Submodule.subset_span ⟨.inr (.inr ⟨(j,i),hji,h.2⟩),rfl⟩

private theorem diag_le : Submodule.span K (Set.range (diag K r)) ≤ S K p := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨.inl i,rfl⟩

variable [CharZero K]

private theorem bracket_allowed {i j k l : V r} (a : allowed p i j) (b : allowed p k l) :
    ⁅atom K i j,atom K k l⁆ ∈ S K p := by
  rw [LieRing.of_associative_ring_bracket, mul_atoms, mul_atoms]
  by_cases e : j = k
  · subst k
    rw [if_pos rfl]
    by_cases f : l = i
    · subst l
      rw [if_pos rfl, diff_diagonal]
      exact diag_le K p (Submodule.sub_mem _ (normalized_mem K _) (normalized_mem K _))
    · rw [if_neg f, sub_zero]
      exact allowed_mem K p (compose_allowed p a b) (Ne.symm f)
  · rw [if_neg e, zero_sub]
    apply Submodule.neg_mem
    by_cases f : l = i
    · subst l
      rw [if_pos rfl]
      exact allowed_mem K p (compose_allowed p b a) (Ne.symm e)
    · rw [if_neg f]
      exact Submodule.zero_mem _

private theorem diag_in_cartan (i : Fin r) : diag K r i ∈ cartanSpan K .A r := by
  rw [← diag_span]
  exact Submodule.subset_span ⟨i,rfl⟩

private theorem bracket_diag_vec (i : Fin r) (s : Signed p) :
    ⁅diag K r i, vec K p s⁆ ∈ S K p := by
  unfold vec atom
  rw [cartan_lie_unit (diag_in_cartan K i)]
  exact (S K p).smul_mem _ (Submodule.subset_span ⟨.inr s,rfl⟩)

private theorem bracket_basis (u v : Fin r ⊕ Signed p) :
    ⁅basisVec K p u,basisVec K p v⁆ ∈ S K p := by
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      change ⁅diag K r i,diag K r j⁆ ∈ _
      rw [span_commute K .A r _ _ (diag_in_cartan K i) (diag_in_cartan K j)]
      exact Submodule.zero_mem _
    | inr s => exact bracket_diag_vec K p i s
  | inr s =>
    cases v with
    | inl j =>
      rw [← lie_skew]
      exact (S K p).neg_mem (bracket_diag_vec K p j s)
    | inr t => exact bracket_allowed K p (allowed_ends p s) (allowed_ends p t)

private theorem closed_span {x y : Mat K .A r} (hx : x ∈ S K p) (hy : y ∈ S K p) :
    ⁅x,y⁆ ∈ S K p := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact bracket_basis K p u v
  | zero_left => rw [zero_lie]; exact (S K p).zero_mem
  | zero_right => rw [lie_zero]; exact (S K p).zero_mem
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_lie]; exact (S K p).add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [lie_add]; exact (S K p).add_mem h₁ h₂
  | smul_left _ _ _ _ _ h => rw [smul_lie]; exact (S K p).smul_mem _ h
  | smul_right _ _ _ _ _ h => rw [lie_smul]; exact (S K p).smul_mem _ h

private theorem link_one {a : Row r} (i : Fin r) (h : a i = false) : Link a i.castSucc i.succ := by
  intro j h₁ h₂
  change i.val ≤ j.val at h₁
  change j.val < i.val + 1 at h₂
  rwa [show j = i from Fin.ext (by omega)]

private theorem gen_le : generators K .A r p ⊆ S K p := by
  rintro _ ((⟨i,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩)
  · apply diag_le
    rw [diag_span]
    exact Submodule.subset_span ⟨i,rfl⟩
  · rw [pos_atom]
    exact Submodule.subset_span ⟨.inr (.inl ⟨(i.castSucc,i.succ), Fin.castSucc_lt_succ i,
      link_one i hi⟩),rfl⟩
  · change (positive K .A r i)ᵀ ∈ S K p
    rw [neg_atom]
    exact Submodule.subset_span ⟨.inr (.inr ⟨(i.castSucc,i.succ), Fin.castSucc_lt_succ i,
      link_one i hi⟩),rfl⟩

theorem span_eq (K : Type) [Field K] [CharZero K] {r : ℕ} (p : Pair r) :
    Submodule.span K (Set.range (basisVec K p)) = (algebra K .A r p).toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i|s,rfl⟩
    · have hd : cartanSpan K .A r ≤ (algebra K .A r p).toSubmodule := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact diagonal_mem K .A r p j
      exact hd (diag_in_cartan K i)
    · exact vec_mem K p s
  · let T : LieSubalgebra K (Mat K .A r) :=
      { toSubmodule := S K p, lie_mem' := closed_span K p }
    suffices algebra K .A r p ≤ T from this
    exact LieSubalgebra.lieSpan_le.mpr (gen_le K p)

end Seaweed.Standard.Line
