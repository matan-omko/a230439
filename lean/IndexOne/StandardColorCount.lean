import IndexOne.StandardColor

/-!
# Counting the full separated pairs

On a connected diagram the first vertex determines the entire proper
colouring. In D₂ both vertices are isolated and either colour can be
chosen independently. The empty diagram has a unique colouring.
-/
namespace Seaweed.Standard
open Family
noncomputable section

variable {X : Family} {r : ℕ}

private theorem earlier_neighbor (hD : X = .D → 3 ≤ r) (i : Fin r) (hi : i.val ≠ 0) :
    ∃ j : Fin r, j.val < i.val ∧ adjacent X r j i := by
  by_cases h : X = .D ∧ i.val + 1 = r
  · have h₃ := hD h.1
    exact ⟨⟨i.val-2,by omega⟩,by simp; omega,by simp only [adjacent,h.1,if_true]; omega⟩
  · refine ⟨⟨i.val-1,by omega⟩,by simp; omega,?_⟩
    unfold adjacent
    split
    · rename_i hd
      have h₁ : i.val + 1 ≠ r := fun he => h ⟨hd,he⟩
      simp only
      omega
    · simp only
      omega

theorem ProperColoring.ext {a b : Composition (r+1)}
    (ha : ProperColoring X r a) (hb : ProperColoring X r b)
    (hD : X = .D → 3 ≤ r) (z : Fin r) (hz : z.val = 0) (h : a z = b z) : a = b := by
  have go (n : ℕ) (i : Fin r) (hi : i.val < n) : a i = b i := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      by_cases h₀ : i.val = 0
      · rwa [show i = z from Fin.ext (h₀.trans hz.symm)]
      obtain ⟨j,hji,hj⟩ := earlier_neighbor hD i h₀
      have he := ih j (by omega)
      have he₁ := Bool.eq_not_iff.mpr (ha j i hj)
      have he₂ := Bool.eq_not_iff.mpr (hb j i hj)
      exact Bool.not_inj (he₁.symm.trans (he.trans he₂))
  exact funext fun i => go r i i.isLt

private abbrev Full (X : Family) (r : ℕ) :=
  {p : Pair r // Separated X r p ∧ active r p = Set.univ}

private theorem full_ext (p q : Full X r) (h : p.val.1 = q.val.1) : p = q := by
  have hp := (separated_all_iff X r _).mp p.property
  have hq := (separated_all_iff X r _).mp q.property
  exact Subtype.ext (Prod.ext h (by rw [hp.2,hq.2,h]))

private def pairOf {a : Composition (r+1)} (h : ProperColoring X r a) : Full X r :=
  ⟨(a,fun i => !(a i)), (separated_all_iff X r _).mpr ⟨h,rfl⟩⟩

private theorem connected_count (hr : 0 < r) (hD : X = .D → 3 ≤ r) :
    Nat.card (Full X r) = 2 := by
  let z : Fin r := ⟨0,hr⟩
  let f : Full X r → Bool := fun p => p.val.1 z
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      exact full_ext p q (((separated_all_iff X r _).mp p.property).1.ext
        ((separated_all_iff X r _).mp q.property).1 hD z rfl h)
    · intro b
      by_cases h : color X r z = b
      · exact ⟨pairOf (color_proper X r), h⟩
      have ht : ProperColoring X r (fun i => !(color X r i)) :=
        fun i j hij e => color_proper X r i j hij (Bool.not_inj e)
      exact ⟨pairOf ht,(Bool.eq_not_iff.mpr (Ne.symm h)).symm⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card]
  rfl

private theorem isolated_count (h : ∀ i j, ¬ adjacent X r i j) :
    Nat.card (Full X r) = 2^r := by
  let f : Full X r → (Fin r → Bool) := fun p => p.val.1
  have hf : Function.Bijective f := by
    refine ⟨fun p q hp => full_ext p q hp, ?_⟩
    intro a
    have ha : ProperColoring X r a := fun i j hij => (h i j hij).elim
    exact ⟨pairOf ha,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_fin]
  rfl

/-- Ordered pairs, including the exceptional disconnected and empty diagrams. -/
theorem color_count (X : Family) (r : ℕ) (hr : X.startsAt ≤ r) :
    Nat.card {p : Pair r // Separated X r p ∧ active r p = Set.univ} =
      if r = 0 then 1 else if X = .D ∧ r = 2 then 4 else 2 := by
  split
  · subst r
    exact isolated_count (X := X) (r := 0) (by intro i; exact Fin.elim0 i)
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact isolated_count (X := .D) (r := 2) (by
      intro i j
      simp only [adjacent,if_true]
      omega)
  · rename_i h
    apply connected_count (by omega)
    rintro rfl
    simp only [startsAt] at hr
    have h₂ : r ≠ 2 := fun he => h ⟨rfl,he⟩
    omega

end
end Seaweed.Standard
