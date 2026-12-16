import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import IndexOne.Distribution

/-!
# Exact counting of signed incidence constraints

A pin sets one coordinate to zero. An edge equates two coordinates with
either sign. The linear forms have coefficients in an arbitrary field of
characteristic different from two. The colors can instead be elements of
any finite abelian group with no elements of order two.

The proof chooses a coordinate that can be nonzero on some solution over
the field, then uses this solution to split off one free color. Pinning the
coordinate increases the rank by one. The same argument also proves that
signed incidence rank is independent of the field away from characteristic
two.
-/

noncomputable section
namespace Seaweed.Cascade
open Module
open scoped Classical

inductive Atom (ι : Type)
  | pin (i : ι)
  | same (i j : ι)
  | opp (i j : ι)

abbrev Row (ι : Type) := Set (Atom ι)

variable {ι : Type}
variable {C D : Type} [AddCommGroup C] [AddCommGroup D]

def Atom.ok (w : ι → C) : Atom ι → Prop
  | .pin i => w i = 0
  | .same i j => w i = w j
  | .opp i j => w i = -w j

def Valid (s : Row ι) (w : ι → C) : Prop := ∀ e ∈ s, e.ok w

abbrev Solutions (s : Row ι) (C : Type) [AddCommGroup C] := {w : ι → C // Valid s w}

variable {s t : Row ι} {x y : ι → C} {i : ι}

theorem valid_union : Valid (s ∪ t) x ↔ Valid s x ∧ Valid t x := by
  constructor
  · exact fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩
  · rintro ⟨hs,ht⟩ e (he | he)
    · exact hs e he
    · exact ht e he

theorem valid_pin : Valid (insert (.pin i) s) x ↔ x i = 0 ∧ Valid s x := by
  simp [Valid,Atom.ok]

theorem valid_zero (s : Row ι) : Valid s (0 : ι → C) := by
  rintro e _
  cases e <;> simp [Atom.ok]

theorem Valid.add (hx : Valid s x) (hy : Valid s y) : Valid s (x+y) := by
  intro e he
  specialize hx e he
  specialize hy e he
  cases e <;> simp only [Atom.ok, Pi.add_apply] at *
  · rw [hx, hy, add_zero]
  · rw [hx, hy]
  · rw [hx, hy, neg_add]

theorem Valid.sub (hx : Valid s x) (hy : Valid s y) : Valid s (x-y) := by
  intro e he
  specialize hx e he
  specialize hy e he
  cases e <;> simp only [Atom.ok, Pi.sub_apply] at *
  · rw [hx, hy, sub_zero]
  · rw [hx, hy]
  · rw [hx, hy, neg_sub_neg, neg_sub]

theorem Valid.map (hx : Valid s x) (f : C → D)
    (hz : f 0 = 0) (hn : ∀ a, f (-a) = -f a) : Valid s (f ∘ x) := by
  intro e he
  specialize hx e he
  cases e <;> simp only [Atom.ok,Function.comp_apply] at *
  · rw [hx,hz]
  · rw [hx]
  · rw [hx,hn]

private def paint (a : C) (d : D) (b : C) : D :=
  if b = a then d else if b = -a then -d else 0

private theorem paint_neg {a : C} (ha : a ≠ -a) (d : D) (b : C) :
    paint a d (-b) = -paint a d b := by
  by_cases h : b = a
  · subst b
    simp [paint,Ne.symm ha]
  by_cases g : b = -a
  · subst b
    simp [paint,Ne.symm ha]
  simp [paint,h,g,neg_eq_iff_eq_neg]

theorem Valid.paint_at (hx : Valid s x) (hi : x i ≠ 0) (hn : x i ≠ -x i) (d : D) :
    ∃ y : ι → D, Valid s y ∧ y i = d := by
  refine ⟨paint (x i) d ∘ x, hx.map _ ?_ (paint_neg hn d), by simp [paint]⟩
  simp [paint,Ne.symm hi,hi]

/-- Choosing one arbitrary color is equivalent to dropping a free coordinate. -/
private def splitAt (hx : Valid s x) (hi : x i ≠ 0) (hn : x i ≠ -x i)
    (D : Type) [AddCommGroup D] :
    Solutions s D ≃ D × Solutions (insert (.pin i) s) D := by
  choose extend valid value using hx.paint_at hi hn (D := D)
  exact
    { toFun := fun w =>
        (w.val i, ⟨w.val - extend (w.val i),
          valid_pin.mpr ⟨by simp [value],w.property.sub (valid _)⟩⟩)
      invFun := fun p =>
        ⟨p.2.val + extend p.1,(valid_pin.mp p.2.property).2.add (valid _)⟩
      left_inv := by intro w; apply Subtype.ext; exact sub_add_cancel _ _
      right_inv := by
        rintro ⟨d,w⟩
        have he : (w.val + extend d) i = d := by
          simp [(valid_pin.mp w.property).1,value]
        apply Prod.ext he
        apply Subtype.ext
        change w.val + extend d - extend ((w.val + extend d) i) = w.val
        rw [he,add_sub_cancel_right] }

variable (K : Type) [Field K]

/-- A signed incidence row as a linear functional on the coordinate space. -/
def Atom.form : Atom ι → Module.Dual K (ι → K)
  | .pin i => LinearMap.proj (R := K) (φ := fun _ : ι => K) i
  | .same i j => LinearMap.proj (R := K) (φ := fun _ : ι => K) i - LinearMap.proj (R := K) (φ := fun _ : ι => K) j
  | .opp i j => LinearMap.proj (R := K) (φ := fun _ : ι => K) i + LinearMap.proj (R := K) (φ := fun _ : ι => K) j

def span (s : Row ι) : Submodule K (Module.Dual K (ι → K)) :=
  Submodule.span K (Atom.form K '' s)

def rk (s : Row ι) : ℕ := finrank K (span K s)

theorem form_valid (e : Atom ι) (w : ι → K) : e.form K w = 0 ↔ e.ok w := by
  cases e <;> simp [Atom.form,Atom.ok,sub_eq_zero,eq_neg_iff_add_eq_zero]

theorem valid_iff (w : ι → K) :
    Valid s w ↔ w ∈ (span K s).dualCoannihilator := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨e,he,rfl⟩ := hf
      exact (form_valid K e w).mpr (h e he)
    | zero => rfl
    | add f g _ _ hf hg => simp [hf,hg]
    | smul c f _ hf => simp [hf]
  · intro h e he
    exact (form_valid K e w).mp (h _ (Submodule.subset_span ⟨e,he,rfl⟩))

theorem span_union : span K (s ∪ t) = span K s ⊔ span K t := by
  rw [span,Set.image_union,Submodule.span_union]
  rfl

variable [Fintype ι]

theorem rk_le (s : Row ι) : rk K s ≤ Fintype.card ι := by
  have h := (span K s).finrank_le
  rwa [Subspace.dual_finrank_eq,Module.finrank_pi] at h

theorem rk_union_le (s t : Row ι) : rk K (s ∪ t) ≤ rk K s + rk K t := by
  unfold rk
  rw [span_union]
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

theorem rk_pin {x : ι → K} (hx : Valid s x) (hi : x i ≠ 0) :
    rk K (insert (.pin i) s) = rk K s + 1 := by
  let p := Atom.form K (Atom.pin i : Atom ι)
  have ha : p ∉ span K s := fun h =>
    hi ((Submodule.mem_dualCoannihilator x).mp ((valid_iff K x).mp hx) p h)
  have hp : p ≠ 0 := fun h => ha (h.symm ▸ (span K s).zero_mem)
  have hl : span K s < Submodule.span K {p} ⊔ span K s := by
    apply lt_of_le_of_ne le_sup_right
    intro eq
    have h : Submodule.span K {p} ≤ span K s := le_sup_left.trans (le_of_eq eq.symm)
    exact ha (h (Submodule.subset_span (Set.mem_singleton _)))
  have h₁ := Submodule.finrank_lt_finrank_of_lt hl
  have h₂ := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span K {p}) (span K s)
  rw [finrank_span_singleton hp] at h₂
  have hs : span K (insert (.pin i) s) = Submodule.span K {p} ⊔ span K s := by
    rw [span, Set.image_insert_eq, Submodule.span_insert]
    rfl
  rw [rk,hs,rk]
  omega

/-- Full rank forces all admissible colors to vanish. -/
theorem card_top (s : Row ι) (h : rk K s = Fintype.card ι)
    (C : Type) [AddCommGroup C] (odd : ∀ a : C, a ≠ 0 → a ≠ -a) :
    Nat.card (Solutions s C) = 1 := by
  have only (w : Solutions s C) : w.val = 0 := by
    funext i
    change w.val i = 0
    by_contra hi
    obtain ⟨x,hx,hval⟩ := w.property.paint_at hi (odd _ hi) (1 : K)
    have hp := rk_pin K hx (i := i) (hval.trans_ne one_ne_zero)
    have hu := rk_le K (insert (.pin i) s)
    omega
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => Subtype.ext ((only a).trans (only b).symm)⟩,⟨⟨0,valid_zero s⟩⟩⟩

theorem free_coord (s : Row ι) (h : rk K s < Fintype.card ι) :
    ∃ x : ι → K, Valid s x ∧ ∃ i, x i ≠ 0 := by
  have he := Subspace.finrank_add_finrank_dualCoannihilator_eq (span K s)
  rw [finrank_pi] at he
  unfold rk at h
  have hn : (span K s).dualCoannihilator ≠ ⊥ := by
    intro hh
    have := Submodule.finrank_eq_zero.mpr hh
    omega
  obtain ⟨x,hx,hnz⟩ := (Submodule.ne_bot_iff _).mp hn
  refine ⟨x,(valid_iff K _).mpr hx,?_⟩
  by_contra! h0
  exact hnz (funext h0)

variable [NeZero (2 : K)]

private theorem field_odd (a : K) (ha : a ≠ 0) : a ≠ -a := by
  intro h
  rw [eq_neg_iff_add_eq_zero, ← two_mul] at h
  exact (mul_ne_zero (NeZero.ne _) ha) h

/-- Every free coordinate contributes one unconstrained color. -/
theorem card (s : Row ι) (C : Type) [AddCommGroup C] [Finite C]
    (odd : ∀ a : C, a ≠ 0 → a ≠ -a) :
    Nat.card (Solutions s C) = Nat.card C ^ (Fintype.card ι - rk K s) := by
  generalize he : Fintype.card ι - rk K s = n
  induction n generalizing s with
  | zero =>
    rw [pow_zero]
    exact card_top K s (by have := rk_le K s; omega) C odd
  | succ n ih =>
    obtain ⟨x,hx,i,hi⟩ := free_coord K s (by omega)
    have hr := rk_pin K hx hi
    rw [Nat.card_congr (splitAt hx hi (field_odd K _ hi) C), Nat.card_prod,
      ih (insert (.pin i) s) (by omega), pow_succ']

theorem card_zmod (s : Row ι) {n : ℕ} (h : Odd n) [NeZero n] :
    Nat.card (Solutions s (ZMod n)) = n ^ (Fintype.card ι - rk K s) := by
  rw [card K s (ZMod n) (fun _ ha => ZMod.ne_neg_self h ha),
      Nat.card_eq_fintype_card, ZMod.card]

/-- In particular reduction modulo 3 preserves the rank, for every union
of signed rows, including repeated edges and pinned vertices. -/
theorem rank_invariance (L : Type) [Field L] [NeZero (2 : L)] (s : Row ι) :
    rk K s = rk L s := by
  have eq := (card_zmod K s (n := 3) (by decide)).symm.trans
    (card_zmod L s (n := 3) (by decide))
  have hl := rk_le L s
  have hk := rk_le K s
  have := (pow_right_strictMono₀ (by decide : (1 : ℕ) < 3)).injective eq
  omega

end Seaweed.Cascade
