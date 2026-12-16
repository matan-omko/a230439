import IndexOne.BCDEquivalences

/-!
# Seaweeds in Mathlib's classical representations

In each classical algebra impose both level inequalities on all nonzero
entries. Reindexing and the diagonal conjugation for B leave the zero
pattern unchanged, so the full Lie equivalences restrict to the
seaweeds for every pair of rows.
-/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix LieAlgebra

variable (K : Type) [Field K] (X : Family) {r : ℕ} {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem filter_mul (R : n → n → Prop) (ht : ∀ i j k, R i j → R j k → R i k)
    {m l : Matrix n n K} (hm : ∀ i j, m i j ≠ 0 → R i j) (hl : ∀ i j, l i j ≠ 0 → R i j)
    (i j : n) (h : ¬ R i j) : (m * l) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : m i k = 0
  · rw [he,zero_mul]
  by_cases hg : l k j = 0
  · rw [hg,mul_zero]
  exact (h (ht i k j (hm i k he) (hl k j hg))).elim

private def filterAlg (S : LieSubalgebra K (Matrix n n K)) (R : n → n → Prop)
    (ht : ∀ i j k, R i j → R j k → R i k) : LieSubalgebra K (Matrix n n K) where
  carrier := {m | m ∈ S ∧ ∀ i j, m i j ≠ 0 → R i j}
  zero_mem' := ⟨S.zero_mem,fun _ _ h => (h rfl).elim⟩
  add_mem' := by
    rintro m l ⟨hm,h⟩ ⟨hl,g⟩
    refine ⟨S.add_mem hm hl,fun i j he => ?_⟩
    by_cases hf : m i j = 0
    · exact g i j (by simpa [hf] using he)
    exact h i j hf
  smul_mem' := by
    rintro c m ⟨hm,h⟩
    exact ⟨S.smul_mem c hm,fun i j he => h i j (by intro hf; simp [hf] at he)⟩
  lie_mem' := by
    rintro m l ⟨hm,h⟩ ⟨hl,g⟩
    refine ⟨S.lie_mem hm hl,fun i j he => ?_⟩
    by_contra hn
    exact he (by rw [Ring.lie_def,Matrix.sub_apply,filter_mul K R ht h g i j hn,
      filter_mul K R ht g h i j hn,sub_self])

/-- Two triangularity constraints inside the specified classical Lie algebra. -/
def classicalSeaweed (p : Pair r) (e : n ≃ Point X r) (S : LieSubalgebra K (Matrix n n K)) :
    LieSubalgebra K (Matrix n n K) :=
  filterAlg K S (fun i j => lv X p.1 (e i).val ≤ lv X p.1 (e j).val ∧
    lv X p.2 (e j).val ≤ lv X p.2 (e i).val)
    (fun _ _ _ h g => ⟨h.1.trans g.1,g.2.trans h.2⟩)

theorem mem_classicalSeaweed (p : Pair r) (e : n ≃ Point X r) (S : LieSubalgebra K (Matrix n n K))
    (m : Matrix n n K) :
    m ∈ classicalSeaweed K X p e S ↔ m ∈ S ∧ ∀ i j, m i j ≠ 0 →
      lv X p.1 (e i).val ≤ lv X p.1 (e j).val ∧
      lv X p.2 (e j).val ≤ lv X p.2 (e i).val := Iff.rfl

variable [CharZero K]

private def restrictClassical (hx : X ≠ .A) (hr : X.startsAt ≤ r) (p : Pair r)
    (e : n ≃ Point X r) (S : LieSubalgebra K (Matrix n n K))
    (f : Sea K X (r := r) (fun _ => false,fun _ => false) ≃ₗ⁅K⁆ S)
    (g : Mat K X r ≃ₗ⁅K⁆ Matrix n n K)
    (hf : ∀ x, (f x).val = g x.val)
    (hg : ∀ m i j, g m i j ≠ 0 ↔ m (e i) (e j) ≠ 0) :
    Sea K X p ≃ₗ⁅K⁆ classicalSeaweed K X p e S := by
  refine LieEquiv.ofSubalgebras (algebra K X r p) _ g ?_
  apply LieSubalgebra.ext
  intro m
  rw [LieSubalgebra.mem_map,mem_classicalSeaweed]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have h := (mem_iff K X hx hr p a).mp ha
    have hs : a ∈ algebra K X r (fun _ => false,fun _ => false) := by
      rw [full_eq_skewAdjoint K X hx hr,mem_skewAdjoint_iff]
      exact h.1
    refine ⟨?_,fun i j hn => h.2 _ _ ((hg a i j).mp hn)⟩
    change g a ∈ S
    rw [← show (f ⟨a,hs⟩).val = g a from hf ⟨a,hs⟩]
    exact (f _).property
  · rintro ⟨hs,h⟩
    obtain ⟨x,hx'⟩ := f.surjective ⟨m,hs⟩
    have hgm : g x.val = m := (hf x).symm.trans (congrArg Subtype.val hx')
    refine ⟨x.val,(mem_iff K X hx hr p x.val).mpr ⟨?_,?_⟩,hgm⟩
    · exact ((mem_iff K X hx hr _ x.val).mp x.property).1
    · intro i j
      obtain ⟨u,rfl⟩ := e.surjective i
      obtain ⟨v,rfl⟩ := e.surjective j
      intro hn
      exact h u v (by rw [← hgm]; exact (hg _ u v).mpr hn)


abbrev seaSp (p : Pair r) :=
  classicalSeaweed K .C p (orderC r) (Symplectic.sp (Fin r) K)

abbrev seaTypeD (p : Pair r) :=
  classicalSeaweed K .D p (orderD r) (Orthogonal.typeD (Fin r) K)

abbrev seaTypeB (p : Pair r) :=
  classicalSeaweed K .B p (orderB r) (Orthogonal.typeB (Fin r) K)

def seaEquivSp (hr : Family.C.startsAt ≤ r) (p : Pair r) :
    Sea K .C p ≃ₗ⁅K⁆ seaSp K p :=
  restrictClassical K .C (by decide) hr p (orderC r) _ (fullEquivSp K hr)
    (Matrix.reindexLieEquiv (orderC r).symm) (fun _ => rfl) (fun _ _ _ => Iff.rfl)

def seaEquivTypeD (hr : Family.D.startsAt ≤ r) (p : Pair r) :
    Sea K .D p ≃ₗ⁅K⁆ seaTypeD K p :=
  restrictClassical K .D (by decide) hr p (orderD r) _ (fullEquivTypeD K hr)
    (Matrix.reindexLieEquiv (orderD r).symm) (fun _ => rfl) (fun _ _ _ => Iff.rfl)

private theorem scaleB_ne (i : Unit ⊕ Fin r ⊕ Fin r) : scaleB K i ≠ 0 := by
  rcases i with i|i|i <;> simp [scaleB]

def seaEquivTypeB (hr : Family.B.startsAt ≤ r) (p : Pair r) :
    Sea K .B p ≃ₗ⁅K⁆ seaTypeB K p := by
  let P := Matrix.diagonal (scaleB K (r := r))
  let g := Matrix.lieConj P (scaleB_isUnit K r).invertible
  refine restrictClassical K .B (by decide) hr p (orderB r) _ (fullEquivTypeB K hr)
    ((Matrix.reindexLieEquiv (orderB r).symm).trans g) (fun _ => rfl) ?_
  intro m i j
  let a := Matrix.reindexLieEquiv (orderB r).symm m
  have h : g a * P = P * a := by
    rw [show g a = P * a * P⁻¹ from Matrix.lieConj_apply _ _ _, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det _).mp (scaleB_isUnit K r)),
      Matrix.mul_one]
  have he := congrArg (fun z => z i j) h
  change (g a * Matrix.diagonal (scaleB K (r := r))) i j = (Matrix.diagonal (scaleB K (r := r)) * a) i j at he
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at he
  change g a i j ≠ 0 ↔ a i j ≠ 0
  exact not_congr (by
    constructor
    · intro hz
      rw [hz,zero_mul] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (scaleB_ne K i)
    · intro hz
      rw [hz,mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (scaleB_ne K j))

end Seaweed.Standard.Fold
