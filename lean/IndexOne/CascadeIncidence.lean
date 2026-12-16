import IndexOne.CascadeDistribution
import IndexOne.PinDefs

/-! # Signed incidence rows of block reflections -/
namespace Seaweed.Cascade
open Module
noncomputable section
open scoped Classical

variable {r p n d : ℕ} {s : Bool} {xs : List ℕ} {C : Type} [AddCommGroup C]

def pad (w : Fin r → C) (i : ℕ) : C := if h : i < r then w ⟨i,h⟩ else 0

def switched (s : Bool) (w : Fin r → C) (i : ℕ) : C :=
  if s = true ∧ i+1 = r then -pad w i else pad w i

def PalOn {α : Type} (n : ℕ) (f : ℕ → α) : Prop := ∀ i < n, f (n-1-i) = f i

def FlatOn {α : Type} : List ℕ → (ℕ → α) → Prop
  | [], _ => True
  | n::ns, f => PalOn n f ∧ FlatOn ns (fun i => f (n+i))

def edge (s : Bool) (i j : Fin r) : Atom (Fin r) :=
  if s = true ∧ j.val+1 = r then .opp i j else .same i j

def arcs (r d n k : ℕ) (s : Bool) : Row (Fin r) :=
  {e | ∃ i j : Fin r, d ≤ i.val ∧ i.val < d+k ∧ i.val + j.val + 1 = d+d+n ∧ e = edge s i j}

def pins (r d p : ℕ) : Row (Fin r) :=
  {e | ∃ i : Fin r, d ≤ i.val ∧ i.val < d+p ∧ e = .pin i}

def rowAt (r : ℕ) : ℕ → List ℕ → ℕ → Bool → Row (Fin r)
  | d, [], p, _ => pins r d p
  | d, n::ns, p, s => arcs r d n (n/2) s ∪ rowAt r (d+n) ns p s

/-- Place the reversal edges of a row, then the p pins just after it.
The sign parameter negates the last coordinate in the edge equations. -/
def incidence (r : ℕ) (xs : List ℕ) (p : ℕ) (s : Bool) : Row (Fin r) :=
  rowAt r 0 xs p s

@[simp] theorem pad_fin (w : Fin r → C) (i : Fin r) : pad w i.val = w i :=
  dif_pos i.isLt

@[simp] theorem switched_false (w : Fin r → C) : switched false w = pad w := by
  funext i
  simp [switched]

theorem switched_zero (s : Bool) (w : Fin r → C) (i : ℕ) : switched s w i = 0 ↔ pad w i = 0 := by
  unfold switched
  split <;> simp

theorem flat_bool (xs : List ℕ) (f : ℕ → Bool) : FlatOn xs f ↔ JR.Flat xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons n ns ih => rw [FlatOn,JR.Flat,ih]; rfl

theorem rk_insert (K : Type) [Field K] {ι : Type} [Fintype ι] {s : Row ι} {e : Atom ι}
    {x : ι → K} (hx : Valid s x) (hi : ¬e.ok x) :
    rk K (insert e s) = rk K s + 1 := by
  let p := Atom.form K e
  have ha : p ∉ span K s := fun h =>
    hi ((form_valid K e x).mp ((Submodule.mem_dualCoannihilator x).mp ((valid_iff K x).mp hx) p h))
  have hp : p ≠ 0 := fun h => ha (h.symm ▸ (span K s).zero_mem)
  have hl : span K s < Submodule.span K {p} ⊔ span K s := by
    apply lt_of_le_of_ne le_sup_right
    intro eq
    have h : Submodule.span K {p} ≤ span K s := le_sup_left.trans (le_of_eq eq.symm)
    exact ha (h (Submodule.subset_span (Set.mem_singleton _)))
  have h₁ := Submodule.finrank_lt_finrank_of_lt hl
  have h₂ := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span K {p}) (span K s)
  rw [finrank_span_singleton hp] at h₂
  have hs : span K (insert e s) = Submodule.span K {p} ⊔ span K s := by
    rw [span, Set.image_insert_eq, Submodule.span_insert]
    rfl
  rw [rk,hs,rk]
  omega

theorem valid_pins {w : Fin r → C} (h : d+p ≤ r) :
    Valid (pins r d p) w ↔ ∀ i, d ≤ i → i < d+p → pad w i = 0 := by
  constructor
  · intro hv i hd hi
    let j : Fin r := ⟨i,by omega⟩
    have e : w j = 0 := hv (.pin j) ⟨j,hd,hi,rfl⟩
    exact (pad_fin w j).trans e
  · rintro hh _ ⟨i,hd,hi,rfl⟩
    exact (pad_fin w i).symm.trans (hh i.val hd hi)

theorem edge_iff {w : Fin r → C} {i j : Fin r} (h : i.val < j.val) :
    (edge s i j).ok w ↔ switched s w j.val = switched s w i.val := by
  have hi : i.val + 1 ≠ r := by omega
  by_cases hj : s = true ∧ j.val+1 = r
  · simp [edge,switched,hj,hi,Atom.ok,eq_comm (a := w i)]
  · simp [edge,switched,hj,hi,Atom.ok,eq_comm (a := w i)]

theorem valid_arcs {w : Fin r → C} (h : d+n ≤ r) :
    Valid (arcs r d n (n/2) s) w ↔ PalOn n (fun i => switched s w (d+i)) := by
  constructor
  · intro hv
    have g (i : ℕ) (hi : i < n/2) :
        switched s w (d+(n-1-i)) = switched s w (d+i) := by
      let x : Fin r := ⟨d+i,by omega⟩
      let y : Fin r := ⟨d+(n-1-i),by omega⟩
      exact (edge_iff (i := x) (j := y) (by dsimp [x,y]; omega)).mp
        (hv _ ⟨x,y,by dsimp [x]; omega,by dsimp [x]; omega,by dsimp [x,y]; omega,rfl⟩)
    intro i hi
    by_cases hl : i < n/2
    · exact g i hl
    by_cases he : n-1-i = i
    · rw [he]
    · simpa only [show n-1-(n-1-i)=i by omega] using (g (n-1-i) (by omega)).symm
  · rintro hv _ ⟨i,j,h₁,h₂,h₃,rfl⟩
    rw [edge_iff (by omega)]
    simpa only [show d+(i.val-d) = i.val by omega,
      show d+(n-1-(i.val-d)) = j.val by omega] using hv (i.val-d) (by omega)

theorem valid_rowAt {w : Fin r → C} (h : d + xs.sum+p ≤ r) :
    Valid (rowAt r d xs p s) w ↔ FlatOn xs (fun i => switched s w (d+i)) ∧
      ∀ i, d+xs.sum ≤ i → i < d+xs.sum+p → pad w i = 0 := by
  induction xs generalizing d with
  | nil => simpa [rowAt,FlatOn] using (valid_pins (w := w) (p := p) (d := d) (by simpa using h))
  | cons n ns ih =>
    rw [List.sum_cons] at h
    rw [rowAt, valid_union,valid_arcs (by omega),ih (by omega),FlatOn,List.sum_cons]
    simp only [Nat.add_assoc,and_assoc]

theorem valid_iff_flat {w : Fin r → C} (h : xs.sum+p ≤ r) :
    Valid (incidence r xs p s) w ↔ FlatOn xs (switched s w) ∧
      ∀ i, xs.sum ≤ i → i < xs.sum+p → pad w i = 0 := by
  simpa [incidence] using valid_rowAt (s := s) (w := w) (d := 0) (xs := xs)
    (p := p) (by simpa using h)


theorem full_iff (K : Type) [Field K] (b : Row (Fin r)) :
    (∀ w : Fin r → K, Valid b w → w = 0) ↔ rk K b = r := by
  have hle := rk_le K b
  rw [Fintype.card_fin] at hle
  constructor
  · intro hz
    by_contra hn
    obtain ⟨x,hx,i,hi⟩ := free_coord K b (by rw [Fintype.card_fin]; omega)
    exact hi (congrFun (hz x hx) i)
  · intro h w hw
    funext i
    by_contra hn
    have h₁ := rk_pin K hw (i := i) hn
    have h₂ := rk_le K (insert (.pin i) b)
    rw [Fintype.card_fin] at h₂
    omega

theorem compl_iff (K : Type) [Field K] (s t : Row (Fin r)) :
    IsCompl (span K s) (span K t) ↔
      ((∀ w : Fin r → K, Valid s w → Valid t w → w = 0) ∧ rk K s + rk K t = r) := by
  have he :
      (∀ w : Fin r → K, Valid s w → Valid t w → w = 0) ↔ rk K (s ∪ t) = r := by
    rw [← full_iff K]
    simp only [valid_union,and_imp]
  let rows (b : Bool) : Row (Fin r) := if b then s else t
  have h₀ := idx_zero_iff K rows true false
  change _ ↔ IsCompl (span K s) (span K t) at h₀
  rw [← h₀,he]
  have hl := rk_le K (s ∪ t)
  have hu := rk_union_le K s t
  rw [Fintype.card_fin] at hl
  unfold idx Profile.indexValue
  rw [Fintype.card_fin]
  change (r - rk K (s ∪ t)) + (rk K s + rk K t - rk K (s ∪ t)) = 0 ↔ _
  omega

theorem FlatOn.map {α β : Type} {x : ℕ → α} (h : FlatOn xs x) (f : α → β) :
    FlatOn xs (f ∘ x) := by
  induction xs generalizing x with
  | nil => trivial
  | cons n ns ih =>
    rw [FlatOn] at h ⊢
    exact ⟨fun i hi => congrArg f (h.1 i hi),ih h.2⟩

theorem FlatOn.congr {α : Type} {x y : ℕ → α} (h : FlatOn xs x)
    (e : ∀ i, i < xs.sum → x i = y i) : FlatOn xs y := by
  induction xs generalizing x y with
  | nil => trivial
  | cons n ns ih =>
    rw [List.sum_cons] at e
    rw [FlatOn] at h ⊢
    refine ⟨fun i hi => ?_, ih h.2 (fun i hi => e (n+i) (by omega))⟩
    rw [← e i (by omega),← e (n-1-i) (by omega),h.1 i hi]

theorem FlatOn.iff_congr {α : Type} {x y : ℕ → α}
    (e : ∀ i, i < xs.sum → x i = y i) : FlatOn xs x ↔ FlatOn xs y :=
  ⟨fun h => h.congr e,fun h => h.congr fun i hi => (e i hi).symm⟩

theorem switch_inside {w : Fin r → C} (s : Bool) {i : ℕ} (hi : i+1 < r) :
    switched s w i = pad w i := by simp [switched,hi.ne]

theorem switch_twice (s : Bool) (f : ℕ → C) {i : ℕ} (hi : i < r) :
    switched s (fun j : Fin r => if s = true ∧ j.val+1 = r then -f j.val else f j.val) i = f i := by
  by_cases h : s = true ∧ i+1 = r <;> simp [switched,pad,hi,h]

end
end Seaweed.Cascade
