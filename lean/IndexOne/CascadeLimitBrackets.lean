import IndexOne.CascadeLimitChain

/-!
# Recovering the leading form from the Cartan action

Jacobi forces every nonzero bracket coefficient to have the sum of the
two input weights. A height vector therefore gives the filtration, and
the coroot calculation determines which pairs survive in top degree.
-/
namespace Seaweed.CascadeLimit.Chain
open Module Seaweed.Classical
noncomputable section
variable {K L S O : Type} [Field K] [LieRing L] [LieAlgebra K L] {r : ℕ}
variable (D : Chain K r S O) (e : Basis (Fin r ⊕ S ⊕ O) K L)

def weight : Fin r ⊕ S ⊕ O → RootSpace K r := Sum.elim (fun _ => 0) D.root

def signed : Fin r ⊕ S ⊕ O → ℤ := Sum.elim (fun _ => 0) D.ht

def degree (i : Fin r ⊕ S ⊕ O) := (D.signed i).natAbs

def inCartan : Prop :=
  ∀ (h : Fin r) i, ⁅e (.inl h),e i⁆ = D.weight i (Pi.basisFun K (Fin r) h) • e i

/-- This is a nonvanishing assumption on brackets in L, with no coordinates. -/
def pairsNonzero : Prop :=
  ∀ u, ⁅e (.inr (.inr u)),e (.inr (.inr (D.partner u)))⁆ ≠ 0

def pairCoeff (u : O) :=
  coeff e pick (.inr (.inr u)) (.inr (.inr (D.partner u))) (D.owner u)

variable [Fintype S] [Fintype O]

private theorem diagonal (h : D.inCartan e) (a : Fin r) (i : Fin r ⊕ S ⊕ O) (x : L) :
    e.coord i ⁅e (.inl a),x⁆ = D.weight i (Pi.basisFun K (Fin r) a) * e.coord i x := by
  classical
  conv_lhs => rw [← e.sum_repr x]
  rw [lie_sum,map_sum,Finset.sum_eq_single i]
  · simp only [lie_smul,h a,map_smul,Basis.coord_apply,Basis.repr_self_apply,if_true,smul_eq_mul,
      one_mul,mul_one,mul_comm]
  · intro j _ hji
    simp only [lie_smul,h a,map_smul,Basis.coord_apply,Basis.repr_self_apply,if_neg hji,smul_zero]
  · simp

/-- The root addition rule follows from the Cartan action and Jacobi. -/
theorem support (h : D.inCartan e) {i j k : Fin r ⊕ S ⊕ O}
    (hc : e.repr ⁅e i,e j⁆ k ≠ 0) : D.weight i + D.weight j = D.weight k := by
  apply (Pi.basisFun K (Fin r)).ext
  intro a
  have he := D.diagonal e h a k ⁅e i,e j⁆
  rw [leibniz_lie,h a i,h a j,smul_lie,lie_smul,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,← add_mul] at he
  exact mul_right_cancel₀ hc he

variable [CharZero K]

omit [Fintype S] [Fintype O] [CharZero K] in
private theorem height_signed (x : Fin r ⊕ S ⊕ O) :
    D.weight x D.heightVec = (D.signed x : K) := by
  rcases x with i|j
  · exact (Int.cast_zero (R := K)).symm
  · exact D.height j

theorem filtered (h : D.inCartan e) : Filtered e D.degree pick := by
  intro i j c hc
  have he := D.support e h (i := i) (j := j) (k := pick c) hc
  have hv := congrArg (fun f : RootSpace K r => f D.heightVec) he
  simp only [LinearMap.add_apply,height_signed,← Int.cast_add,Int.cast_inj] at hv
  unfold degree
  rw [← hv]
  exact Int.natAbs_add_le _ _

theorem pairCoeff_ne (h : D.inCartan e) (hn : D.pairsNonzero e) (u : O) :
    D.pairCoeff e u ≠ 0 := by
  intro h0
  apply hn u
  apply e.ext_elem
  intro k
  rw [map_zero,Finsupp.zero_apply]
  by_contra hc
  have he : D.root (.inr u) + D.root (.inr (D.partner u)) = D.weight k :=
    D.support e h hc
  rw [D.pair] at he
  rcases k with i|x
  · exact D.root_ne_zero _ he
  · have hx : .inl (D.owner u) = x := D.distinct he
    subst x
    exact hc h0

omit [Fintype O] [CharZero K] in
private theorem skew (i j : Fin r ⊕ S ⊕ O) :
    initial e D.degree pick i j = -initial e D.degree pick j i := by
  simp only [initial,Matrix.of_apply,coeff,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [add_comm (D.degree i)]
  split
  · rw [← lie_skew (e i) (e j),map_neg,Finsupp.neg_apply]
  · exact neg_zero.symm

omit [Fintype O] [CharZero K] in
private theorem cartan_row (h : D.inCartan e) (a : Fin r) (j : Fin r ⊕ S ⊕ O) :
    initial e D.degree pick (.inl a) j =
      match j with
      | .inr (.inl c) => D.root (.inl c) (Pi.basisFun K (Fin r) a)
      | _ => 0 := by
  classical
  rw [initial, Matrix.of_apply]
  have h0 : D.degree (.inl a) = 0 := rfl
  simp only [coeff,h a,map_smul,Finsupp.smul_apply,smul_eq_mul,Basis.repr_self_apply,
    h0,zero_add]
  rcases j with i|c|u
  · simp [pick]
  · rw [Finset.sum_eq_single c]
    · simp [pick,weight]
    · intro z _ hz
      simp [pick,Ne.symm hz]
    · simp
  · simp [pick]

private theorem single_layer {x y : S ⊕ O} {c : S} (h : D.inCartan e)
    (hn : coeff e pick (.inr x) (.inr y) c ≠ 0)
    (hd : D.degree (pick c) = D.degree (.inr x) + D.degree (.inr y)) :
    ∃ u, x = .inr u ∧ y = .inr (D.partner u) ∧ c = D.owner u :=
  D.classify_degree (D.support e h (i := .inr x) (j := .inr y) (k := pick c) hn) hd

private theorem zero_entry (h : D.inCartan e) (x y : S ⊕ O)
    (hn : ∀ u, x = .inr u → y ≠ .inr (D.partner u)) :
    initial e D.degree pick (.inr x) (.inr y) = 0 := by
  rw [initial,Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro c _
  split
  · rename_i hd
    by_contra hc
    obtain ⟨u,hx,hy,_⟩ := D.single_layer e h hc hd
    exact hn u hx hy
  · rfl

private theorem partner_entry (h : D.inCartan e) (u : O) :
    initial e D.degree pick (.inr (.inr u)) (.inr (.inr (D.partner u))) = D.pairCoeff e u := by
  rw [initial,Matrix.of_apply,Finset.sum_eq_single (D.owner u)]
  · exact if_pos (D.degree_pair u)
  · intro c _ hc
    split
    · rename_i hd
      by_contra he
      obtain ⟨v,hv,_,hv'⟩ := D.single_layer e h he hd
      cases hv
      exact hc hv'
    · rfl
  · simp

theorem leading [DecidableEq O] (h : D.inCartan e) :
    initial e D.degree pick = blocks (columns (D.root ∘ Sum.inl)) D.partner (D.pairCoeff e) := by
  ext i j
  rcases i with a|c|u
  · rw [D.cartan_row e h]
    rcases j with i|j|v <;> rfl
  · rcases j with a|y
    · rw [D.skew e,D.cartan_row e h]
      rfl
    · exact D.zero_entry e h (.inl c) y (by intro _ he; cases he)
  · rcases j with a|c|v
    · rw [D.skew e,D.cartan_row e h]
      exact neg_zero
    · exact D.zero_entry e h (.inr u) (.inl c) (by intro _ _ he; cases he)
    · change _ = if v = D.partner u then _ else _
      split
      · subst v
        exact D.partner_entry e h u
      · rename_i hv
        exact D.zero_entry e h (.inr u) (.inr v) (by intro w hw; cases hw; simpa using hv)

end
end Seaweed.CascadeLimit.Chain
