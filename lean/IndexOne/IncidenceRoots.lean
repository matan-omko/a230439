import IndexOne.ClassicalRows

/-!
# From the literal tail roots to signed incidence spans

We keep the ordinary mirrored differences, including the D fork sign,
and express every tail in its original coordinates. A B tail consists of
pairs of roots eᵢ + eⱼ and eᵢ - eⱼ on successive pairs of coordinates and
possibly a final eᵢ. A C tail consists of 2eᵢ. A D tail has the same pairs
as B without a final singleton. The proofs identify the spans over any
field in which two is nonzero.
-/

namespace Seaweed.Classical
open Cascade RootBits Module
noncomputable section

variable (K : Type) [Field K]

abbrev RootSpace (r : ℕ) := Module.Dual K (Fin r → K)
abbrev RootSpan (r : ℕ) := Submodule K (RootSpace K r)

/-- Coordinate projection. Outside the ambient rank this is zero. -/
def coord (r i : ℕ) : RootSpace K r :=
  if h : i < r then Atom.form K (.pin ⟨i,h⟩) else 0

/-- Paired B/D cascade on a consecutive interval, with an optional singleton. -/
def paired (r d : ℕ) : ℕ → Set (RootSpace K r)
  | 0 => ∅
  | 1 => {coord K r d}
  | p+2 => insert (coord K r d + coord K r (d+1))
      (insert (coord K r d - coord K r (d+1)) (paired r (d+2) p))

def doubled (r d p : ℕ) : Set (RootSpace K r) :=
  {f | ∃ i : ℕ, d ≤ i ∧ i < d+p ∧ f = (2 : K) • coord K r i}

/-- The mirrored roots on completed blocks and the chosen tail roots. -/
def roots (r : ℕ) (xs : List ℕ) (s : Bool) (tail : Set (RootSpace K r)) :=
  Atom.form K '' incidence r xs 0 s ∪ tail

def rootsB (r : ℕ) (a : Composition (r+1)) :=
  let xs := blocks (List.ofFn a)
  roots K r xs false (paired K r xs.sum (r - xs.sum))

def rootsC (r : ℕ) (a : Composition (r+1)) :=
  let xs := blocks (List.ofFn a)
  roots K r xs false (doubled K r xs.sum (r - xs.sum))

def rootsD (r : ℕ) (a : Composition (r+1)) :=
  let w := List.ofFn a
  let xs := blocks (dCuts w)
  let t := r - xs.sum
  roots K r xs (dSign w) (paired K r xs.sum (t - t % 2))

def spanB (r : ℕ) (a : Composition (r+1)) := Submodule.span K (rootsB K r a)
def spanC (r : ℕ) (a : Composition (r+1)) := Submodule.span K (rootsC K r a)
def spanD (r : ℕ) (a : Composition (r+1)) := Submodule.span K (rootsD K r a)

variable {r d p : ℕ}

private theorem split_pins (xs : List ℕ) (d p : ℕ) (s : Bool) :
    rowAt r d xs p s = rowAt r d xs 0 s ∪ pins r (d + xs.sum) p := by
  induction xs generalizing d with
  | nil =>
    have h : pins r d 0 = ∅ := by
      ext f
      exact ⟨by rintro ⟨i,a,b,_⟩; omega, fun h => h.elim⟩
    simp [rowAt,h]
  | cons n ns ih =>
    rw [rowAt, rowAt, ih (d+n), List.sum_cons, Nat.add_assoc, Set.union_assoc]

private theorem pins_le (W : RootSpan K r) :
    Atom.form K '' pins r d p ⊆ W ↔
      ∀ i : ℕ, d ≤ i → i < d+p → coord K r i ∈ W := by
  constructor
  · intro h i a b
    unfold coord
    split
    · rename_i hi
      exact h ⟨.pin ⟨i,hi⟩,⟨⟨i,hi⟩,a,b,rfl⟩,rfl⟩
    · exact W.zero_mem
  · rintro h _ ⟨_,⟨i,a,b,rfl⟩,rfl⟩
    simpa [coord,i.isLt] using h i.val a b

variable [NeZero (2 : K)]

private theorem half (W : RootSpan K r) {x : RootSpace K r} (h : (2 : K) • x ∈ W) :
    x ∈ W := by
  simpa only [inv_smul_smul₀ (NeZero.ne (2 : K))] using W.smul_mem (2 : K)⁻¹ h

private theorem pair_mem (W : RootSpan K r) (x y : RootSpace K r) :
    x+y ∈ W ∧ x-y ∈ W ↔ x ∈ W ∧ y ∈ W := by
  constructor
  · rintro ⟨a,b⟩
    have hx : (2 : K) • x = (x+y)+(x-y) := by rw [two_smul]; abel
    have hy : (2 : K) • y = (x+y)-(x-y) := by rw [two_smul]; abel
    exact ⟨half K W (hx.symm ▸ W.add_mem a b),half K W (hy.symm ▸ W.sub_mem a b)⟩
  · exact fun h => ⟨W.add_mem h.1 h.2,W.sub_mem h.1 h.2⟩

private theorem paired_le {d p : ℕ} (W : RootSpan K r) :
    paired K r d p ⊆ W ↔ ∀ i : ℕ, d ≤ i → i < d+p → coord K r i ∈ W := by
  match p with
  | 0 =>
    rw [paired]
    exact ⟨fun _ _ _ _ => by omega,fun _ => Set.empty_subset _⟩
  | 1 =>
    rw [paired, Set.singleton_subset_iff]
    exact ⟨fun h i _ _ => (show d = i by omega) ▸ h,fun h => h d le_rfl (by omega)⟩
  | p + 2 =>
    rw [paired, Set.insert_subset_iff,Set.insert_subset_iff, ← and_assoc]
    erw [pair_mem K W,
        paired_le (d := d+2) (p := p) W]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩ i hl hu
      by_cases hi : i = d
      · subst i; exact a
      by_cases hj : i = d+1
      · subst i; exact b
      exact c i (by omega) (by omega)
    · intro h
      exact ⟨⟨h _ (by omega) (by omega),h _ (by omega) (by omega)⟩,
        fun i _ _ => h i (by omega) (by omega)⟩

private theorem doubled_le (W : RootSpan K r) :
    doubled K r d p ⊆ W ↔ ∀ i : ℕ, d ≤ i → i < d+p → coord K r i ∈ W := by
  constructor
  · intro h i hl hu
    exact half K W (h ⟨i,hl,hu,rfl⟩)
  · rintro h _ ⟨i,hl,hu,rfl⟩
    exact W.smul_mem _ (h _ hl hu)

omit [NeZero (2 : K)] in
private theorem roots_span (xs : List ℕ) (s : Bool) (tail : Set (RootSpace K r))
    (h : ∀ W : RootSpan K r, tail ⊆ W ↔
      ∀ i : ℕ, xs.sum ≤ i → i < xs.sum+p → coord K r i ∈ W) :
    Submodule.span K (roots K r xs s tail) = Cascade.span K (incidence r xs p s) := by
  have he (W : RootSpan K r) : Submodule.span K (roots K r xs s tail) ≤ W ↔
      Cascade.span K (incidence r xs p s) ≤ W := by
    have heq : incidence r xs p s = incidence r xs 0 s ∪ pins r xs.sum p := by
      simpa [incidence] using split_pins (r := r) xs 0 p s
    rw [Cascade.span,heq,Set.image_union,roots,Submodule.span_le,Submodule.span_le,
      Set.union_subset_iff,Set.union_subset_iff,h W,pins_le]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem spanB_eq (r : ℕ) (a : Composition (r+1)) :
    spanB K r a = Cascade.span K (bc r a) := by
  exact roots_span K _ _ _ (fun W => paired_le K W)

theorem spanC_eq (r : ℕ) (a : Composition (r+1)) :
    spanC K r a = Cascade.span K (bc r a) := by
  exact roots_span K _ _ _ (fun W => doubled_le K W)

theorem spanD_eq (r : ℕ) (a : Composition (r+1)) :
    spanD K r a = Cascade.span K (Seaweed.Classical.d r a) := by
  exact roots_span K _ _ _ (fun W => paired_le K W)

/-- The rank expression in the actual dual space of the root system. -/
def rankIndex (U V : RootSpan K r) :=
  let c := finrank K (U ⊔ V : RootSpan K r)
  (r - c) + (finrank K U + finrank K V - c)

omit [NeZero (2 : K)] in
theorem rankIndex_eq {A : Type} (rows : A → Row (Fin r)) (a b : A) :
    rankIndex K (Cascade.span K (rows a)) (Cascade.span K (rows b)) =
      idx K rows a b := by
  simp only [rankIndex,idx,Profile.indexValue,Function.comp_apply,jointRank,rk,Fintype.card_fin]
  rw [Cascade.span_union]

theorem indexB (r : ℕ) (a b : Composition (r+1)) :
    rankIndex K (spanB K r a) (spanB K r b) = idx K (bc r) a b := by
  rw [spanB_eq,spanB_eq,rankIndex_eq]

theorem indexC (r : ℕ) (a b : Composition (r+1)) :
    rankIndex K (spanC K r a) (spanC K r b) = idx K (bc r) a b := by
  rw [spanC_eq,spanC_eq,rankIndex_eq]

theorem indexD (r : ℕ) (a b : Composition (r+1)) :
    rankIndex K (spanD K r a) (spanD K r b) = idx K (Seaweed.Classical.d r) a b := by
  rw [spanD_eq,spanD_eq,rankIndex_eq]

theorem indexBC (r : ℕ) (a b : Composition (r+1)) :
    rankIndex K (spanB K r a) (spanB K r b) =
      rankIndex K (spanC K r a) (spanC K r b) := by
  rw [indexB,indexC]

end
end Seaweed.Classical
