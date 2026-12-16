import IndexOne.BCDLayerBase

/-!
# Nested arcs and their interval halves

Two arcs in a chunk are nested or equal. Distinct chunks are disjoint.
Each other interval forms one half of an arc, cut at an interior vertex.
-/
namespace Seaweed.Standard.Fold
open Family
variable {r : ℕ} {xs : List ℕ} {d : ℕ} {s : Bool}

private theorem block_lt {i j : ℕ} (h : Block xs d i j) :
    d ≤ i ∧ j < d + xs.sum := by
  induction xs generalizing d with
  | nil => contradiction
  | cons n ns ih =>
    rw [List.sum_cons]
    rcases h with ⟨hl,hr⟩|h
    · omega
    have := ih h
    omega

private theorem arc_block {i j : ℕ} (h : Arc xs d i j) : Block xs d i j := by
  induction xs generalizing d with
  | nil => contradiction
  | cons n ns ih =>
    rcases h with ⟨hl,hr⟩|h
    · exact Or.inl ⟨hl,by omega⟩
    exact Or.inr (ih h)

theorem block_bounds {t : Tag r} (ht : basic (Block xs d) s t) :
    d ≤ start t ∧ start t < d + xs.sum := by
  obtain ⟨i,j,h,hb,rfl⟩ := ht
  obtain ⟨hl,hr⟩ := block_lt hb
  have hij : i.val < j.val := h
  unfold ordinary
  split <;> simp only [start] <;> omega

theorem arc_bounds {t : Tag r} (ht : basic (Arc xs d) s t) :
    d ≤ start t ∧ start t < d + xs.sum := by
  obtain ⟨i,j,h,hb,rfl⟩ := ht
  exact block_bounds ⟨i,j,h,arc_block hb,rfl⟩

private theorem arc_order {i j l u : ℕ} (ha : Arc xs d i j) (hb : Arc xs d l u)
    (hij : i < j) (_hlu : l < u) (hle : l ≤ i) :
    (l = i ∧ u = j) ∨ u < i ∨ (l < i ∧ j < u) := by
  induction xs generalizing d with
  | nil => contradiction
  | cons n ns ih =>
    rcases ha with ⟨ha,h₁⟩|ha <;> rcases hb with ⟨hb,h₂⟩|hb
    · omega
    · have := block_lt (arc_block hb)
      omega
    · have := block_lt (arc_block ha)
      omega
    · exact ih ha hb

private theorem arc_disjoint {i j l u : Fin r} (ha : Arc xs d i j) (hb : Arc xs d l u)
    (hij : i < j) (hlu : l < u) (hle : l.val ≤ i.val)
    (hne : ordinary s l u ≠ ordinary s i j) {x : Fin r} (hx : i ≤ x) (hx' : x ≤ j) :
    x ≠ l ∧ x ≠ u := by
  have hn : ¬ (l.val = i.val ∧ u.val = j.val) := by
    rintro ⟨h,g⟩
    exact hne (congrArg₂ (ordinary s) (Fin.ext h) (Fin.ext g))
  have e := arc_order ha hb hij hlu hle
  simp only [Fin.le_iff_val_le_val,Fin.lt_iff_val_lt_val] at hx hx' hij hlu
  exact ⟨mt Fin.ext_iff.mp (by omega),mt Fin.ext_iff.mp (by omega)⟩

private theorem absent {i j l u : Fin r} (h₁ : i ≠ l ∧ i ≠ u) (h₂ : j ≠ l ∧ j ≠ u)
    (X : Family) : hit X (ordinary s i j) (ordinary s l u) = 0 := by
  unfold ordinary
  split <;> split <;> simp [hit,evalZ,valAt,h₁.1,h₁.2,h₂.1,h₂.2]

theorem arc_orth (X : Family) (_hx : X ≠ .A) {r : ℕ} (xs : List ℕ) (d : ℕ) (s : Bool)
    (_hs : s = true → X = .D) (_hb : d+xs.sum ≤ r) :
    Orthogonal X (basic (r:=r) (Arc xs d) s) := by
  rintro _ _ ⟨i,j,hij,ha,rfl⟩ ⟨l,u,hlu,hb,rfl⟩ hne
  rcases le_total l.val i.val with hle|hle
  · exact absent (arc_disjoint ha hb hij hlu hle hne.symm le_rfl hij.le)
      (arc_disjoint ha hb hij hlu hle hne.symm hij.le le_rfl) X
  · obtain ⟨h₁,h₂⟩ := arc_disjoint hb ha hlu hij hle hne le_rfl hlu.le
    obtain ⟨h₃,h₄⟩ := arc_disjoint hb ha hlu hij hle hne hlu.le le_rfl
    exact absent ⟨h₁.symm,h₃.symm⟩ ⟨h₂.symm,h₄.symm⟩ X

theorem arc_before (X : Family) {i j x y : Fin r} (hij : i < j) (ha : Arc xs d i j)
    (hx : i ≤ x) (hx' : x ≤ j) (hy : i ≤ y) (hy' : y ≤ j) :
    Before X (basic (Arc xs d) s) (ordinary s i j) (ordinary s x y) := by
  rintro b ⟨l,u,hlu,hb,rfl⟩ hl hn
  have e : l.val ≤ i.val := by
    unfold ordinary at hl
    split at hl <;> split at hl <;> simp only [lvl] at hl <;> omega
  exact absent (arc_disjoint ha hb hij hlu e hn hx hx')
    (arc_disjoint ha hb hij hlu e hn hy hy') X

theorem arc_split {i j : Fin r} (hij : i < j) (hb : Block xs d i j)
    (hn : ¬ Arc xs d i j) (hr : d+xs.sum ≤ r) :
    ∃ x k y : Fin r, x < k ∧ k < y ∧ Arc xs d x y ∧ Block xs d x k ∧ Block xs d k y ∧
        ((i = x ∧ j = k) ∨ (i = k ∧ j = y)) := by
  have hi : i.val < j.val := hij
  induction xs generalizing d with
  | nil => contradiction
  | cons n ns ih =>
    rw [List.sum_cons] at hr
    rcases hb with ⟨h,g⟩|hb
    · have hne : i.val + j.val + 1 ≠ d+d+n := fun he => hn (Or.inl ⟨h,he⟩)
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · let y : Fin r := ⟨d+d+n-1-i.val,by omega⟩
        have ey : y.val = d+d+n-1-i.val := rfl
        exact ⟨i,j,y,hij,Fin.lt_def.mpr (by omega), Or.inl ⟨h,by omega⟩,Or.inl ⟨h,g⟩,
          Or.inl ⟨by omega,by omega⟩,Or.inl ⟨rfl,rfl⟩⟩
      · let x : Fin r := ⟨d+d+n-1-j.val,by omega⟩
        have ex : x.val = d+d+n-1-j.val := rfl
        exact ⟨x,i,j,Fin.lt_def.mpr (by omega),hij,Or.inl ⟨by omega,by omega⟩,
          Or.inl ⟨by omega,by omega⟩,Or.inl ⟨h,g⟩,Or.inr ⟨rfl,rfl⟩⟩
    · have ng : ¬Arc ns (d+n) i j := fun h => hn (Or.inr h)
      obtain ⟨x,k,y,h,g,e,f,t,w⟩ := ih hb ng (by omega)
      exact ⟨x,k,y,h,g,Or.inr e,Or.inr f,Or.inr t,w⟩

end Seaweed.Standard.Fold
