import IndexOne.BCDTailGood

/-! # Exhaustion of the classical tail by centers and partner pairs -/
namespace Seaweed.Standard.Fold
open Family
variable {r : ℕ}

private theorem pair_start (d : ℕ) (i : Fin r) (hd : d ≤ i.val)
    (he : (i.val-d)%2 = 0 → i.val+1 < r) :
    ∃ a b : Fin r, d ≤ a.val ∧ (a.val-d)%2 = 0 ∧ b.val = a.val+1 ∧ (i = a ∨ i = b) := by
  by_cases h : (i.val-d)%2 = 0
  · exact ⟨i,⟨i.val+1,he h⟩,hd,h,rfl,Or.inl rfl⟩
  · refine ⟨⟨i.val-1,by omega⟩,i,?_,?_,?_,Or.inr rfl⟩ <;> simp only <;> omega

variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) (hy : X ≠ .C)
include hx hy in
private theorem cross_pair (d : ℕ) (i k : Fin r) (hd : d ≤ i.val)
    (hik : i < k) (hn : ¬ tailMid X d (.diff i k)) :
    ∃ (j : Fin r) (c : Tag r),
      j < k ∧ d ≤ j.val ∧ ¬ tailMid X d (.diff j k) ∧
      Good K X (tailMid X d) (.diff i k) (.plus j k) c ∧
      Good K X (tailMid X d) (.diff j k) (.plus i k) c := by
  obtain ⟨a,b,ha,hp,hb,hor⟩ := pair_start d i hd (by omega)
  have hc : tailMid X d (.plus a b) := ⟨hy,ha,hp,hb⟩
  have hab : a < b := by omega
  have hbk : b < k := by
    rcases hor with rfl|rfl
    · have hne : k.val ≠ i.val+1 := fun he => hn ⟨hy,ha,hp,he⟩
      omega
    · exact hik
  have h1 := good_cross K d X hx hy a b a b k hab hbk hc (Or.inl ⟨rfl,rfl⟩)
  have h2 := good_cross K d X hx hy a b b a k hab hbk hc (Or.inr ⟨rfl,rfl⟩)
  rcases hor with rfl|rfl
  · refine ⟨b,.plus i b,hbk,by omega,?_,h1,h2⟩
    intro h
    have h' : (b.val-d)%2 = 0 := h.2.2.1
    omega
  · refine ⟨a,.plus a i,by omega,ha,?_,h2,h1⟩
    intro h
    have h' : k.val = a.val+1 := h.2.2.2
    omega

include hx hy in
private theorem pair_BD (d : ℕ) :
    Pieces K X (fun t : Tag r => Valid X t ∧ d ≤ start t) (tailMid X d) := by
  intro t ht hn
  obtain ⟨h,hd⟩ := ht
  cases t with
  | diff i k =>
    obtain ⟨j,c,hj,hdj,hnj,hg,_⟩ := cross_pair K X hx hy d i k hd h hn
    exact ⟨.plus j k,c,⟨hj,hdj⟩,hnj,hg⟩
  | plus i k =>
    obtain ⟨j,c,hj,hdj,hnj,_,hg⟩ := cross_pair K X hx hy d i k hd h hn
    exact ⟨.diff j k,c,⟨hj,hdj⟩,hnj,hg.symm⟩
  | tip i =>
    have he : X = .B := Or.resolve_right h hy
    subst X
    change d ≤ i.val at hd
    have heven (hp : (i.val-d)%2 = 0) : i.val+1 < r := by
      have hne : i.val+1 ≠ r := fun hh => hn ⟨hd,Or.inr ⟨rfl,hh,hp⟩⟩
      omega
    obtain ⟨a,b,ha,hp,hb,hor⟩ := pair_start d i hd heven
    have hc : tailMid .B d (.plus a b) := ⟨by decide,ha,hp,hb⟩
    have hg := good_tip_B K d a b (by omega) hc
    rcases hor with rfl|rfl
    · refine ⟨.tip b,.plus i b,⟨h,show d ≤ b.val by omega⟩,?_,hg⟩
      simp [tailMid]
      omega
    · refine ⟨.tip a,.plus a i,⟨h,ha⟩,?_,hg.symm⟩
      simp [tailMid]
      omega

variable [CharZero K]
private theorem pair_C (d : ℕ) :
    Pieces K .C (fun t : Tag r => Valid .C t ∧ d ≤ start t) (tailMid .C d) := by
  rintro t ⟨h,hd⟩ hn
  cases t with
  | diff i j => exact ⟨.plus i j,.tip i,⟨h,hd⟩,by simp [tailMid],good_C K d i j h hd⟩
  | plus i j => exact ⟨.diff i j,.tip i,⟨h,hd⟩,by simp [tailMid],(good_C K d i j h hd).symm⟩
  | tip i => exact (hn ⟨hd,Or.inl rfl⟩).elim

include hx in
theorem tail_pieces (d : ℕ) :
    Pieces K X (fun t : Tag r => Valid X t ∧ d ≤ start t) (tailMid X d) := by
  by_cases h : X = .C
  · subst X
    exact pair_C K d
  · exact pair_BD K X hx h d

end Seaweed.Standard.Fold
