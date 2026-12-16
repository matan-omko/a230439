import IndexOne.Cascade

/-!
# Recovering every index from the signed coordinate data

Use the Tauvel–Yu–Joseph rank expression as the definition of the
combinatorial index. All ranks below are actual dimensions of spans.
No independence of a list of equations is required. The equality of this
expression with a Lie-algebra index is a different theorem.
-/
noncomputable section
namespace Seaweed.Cascade
open Module Finset
open scoped Classical

variable {ι A : Type} [Fintype ι]
variable (K : Type) [Field K]

/-- Rank of the combined constraint span. -/
def jointRank (rows : A → Row ι) (a b : A) := rk K (rows a ∪ rows b)

/-- The sum of the span codimension and the overlap dimension. -/
def idx (rows : A → Row ι) :=
  Profile.indexValue (rk K ∘ rows) (jointRank K rows) (Fintype.card ι)

theorem idx_eq (rows : A → Row ι) (a b : A) :
    idx K rows a b = (Fintype.card ι - jointRank K rows a b) +
      finrank K (span K (rows a) ⊓ span K (rows b) :
        Submodule K (Module.Dual K (ι → K))) := by
  simp only [idx,Profile.indexValue,Function.comp_apply,jointRank,rk]
  rw [span_union, ← Submodule.finrank_sup_add_finrank_inf_eq]
  omega

theorem idx_zero_iff (rows : A → Row ι) (a b : A) :
    idx K rows a b = 0 ↔ IsCompl (span K (rows a)) (span K (rows b)) := by
  rw [idx_eq, Nat.add_eq_zero, Submodule.finrank_eq_zero, isCompl_iff,
    disjoint_iff,codisjoint_iff, and_comm]
  apply and_congr_right
  intro _
  have h := rk_le K (rows a ∪ rows b)
  unfold jointRank rk
  rw [span_union]
  rw [rk,span_union] at h
  constructor
  · intro hz
    apply Submodule.eq_top_of_finrank_eq
    rw [Subspace.dual_finrank_eq, finrank_pi]
    omega
  · intro hs
    rw [hs, finrank_top, Subspace.dual_finrank_eq, finrank_pi,Nat.sub_self]

theorem idx_le (rows : A → Row ι) (a b : A) :
    idx K rows a b ≤ Fintype.card ι := by
  have lo := Submodule.finrank_mono
    (show span K (rows a) ⊓ span K (rows b) ≤ span K (rows a) ⊔ span K (rows b)
      from inf_le_sup)
  have hi := rk_le K (rows a ∪ rows b)
  rw [idx_eq,jointRank,rk,span_union]
  rw [rk,span_union] at hi
  omega

theorem rank_bounds (rows : A → Row ι) (a b : A) :
    jointRank K rows a b ≤ Fintype.card ι ∧
    jointRank K rows a b ≤ (rk K ∘ rows) a + (rk K ∘ rows) b :=
  ⟨rk_le K _, rk_union_le K _ _⟩

variable (rows : A → Row ι)
variable {B : ℕ} [NeZero B]
variable [NeZero (2 : K)]

/-- Compatible colors for one row. -/
def allowed (rows : A → Row ι) (B : ℕ) (a : A) (w : ι → ZMod (B^2)) := Valid (rows a) w

theorem colorLaw (hB : Odd B) :
    Profile.ColorLaw (allowed rows B) (jointRank K rows) (Fintype.card ι) B := by
  intro a b
  have h := card_zmod K (rows a ∪ rows b) (n := B^2) hB.pow
  unfold Solutions at h
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
  simp only [valid_union] at h
  exact h

variable [Fintype A]

/-- A single positive weighted sum of squares, using no pairwise ranks. -/
def score (B : ℕ) [NeZero B] : ℕ :=
  Profile.energy (allowed rows B) (rk K ∘ rows) B

theorem distribution (hB : Odd B) :
    score K rows B = B ^ (Fintype.card ι) *
      ∑ p : A × A, B ^ idx K rows p.1 p.2 :=
  Profile.distribution _ _ _ _ _ (rank_bounds K rows) (colorLaw K rows hB)

omit [NeZero B] in
private theorem power_digits {P : Type} [Fintype P] (f : P → ℕ)
    (hb : Fintype.card P < B) (k : ℕ) :
    ((∑ p : P, B ^ f p) / B^k) % B = (univ.filter (fun p => f p = k)).card := by
  let digit (j : ℕ) (p : P) := if j ≤ f p then B ^ (f p - j) else 0
  let tail (j : ℕ) := ∑ p, digit j p
  let cnt (j : ℕ) := (univ.filter (fun p => f p = j)).card
  have hcnt (j : ℕ) : cnt j < B :=
    (card_filter_le _ _).trans_lt (by rwa [card_univ])
  have step (j : ℕ) : tail j = cnt j + B * tail (j+1) := by
    unfold tail cnt
    rw [card_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rcases lt_trichotomy (f p) j with h|h|h
    · simp [digit,h.ne,not_le.mpr h,not_le.mpr (Nat.lt_succ_of_lt h)]
    · simp [digit,h]
    · simp only [digit,if_pos h.le,if_pos (Nat.succ_le_of_lt h),if_neg h.ne',zero_add]
      rw [show f p - j = (f p - (j+1))+1 by omega,pow_succ']
  have ht (j : ℕ) : (∑ p : P, B ^ f p) / B^j = tail j := by
    induction j with
    | zero => simp [tail,digit]
    | succ j ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih,step j,
        Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt (hcnt j),zero_add]
  rw [ht,step k,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hcnt k)]

/-- Each base-B digit after the first r positions counts exactly one index.
Both sides use arbitrary finite signed incidence rows. -/
theorem all_digits (hB : Odd B) (hb : Fintype.card (A × A) < B) (k : ℕ) :
    (score K rows B / B^(Fintype.card ι + k)) % B =
      (univ.filter (fun p : A × A => idx K rows p.1 p.2 = k)).card := by
  rw [distribution K rows hB,pow_add,← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ (pow_pos hB.pos _)]
  exact power_digits _ hb k

theorem frobenius_digit (hB : Odd B) (hb : Fintype.card (A × A) < B) :
    (score K rows B / B^(Fintype.card ι)) % B =
      (univ.filter (fun p : A × A =>
        IsCompl (span K (rows p.1)) (span K (rows p.2)))).card := by
  simpa only [Nat.add_zero, idx_zero_iff] using all_digits K rows hB hb 0

end Seaweed.Cascade
