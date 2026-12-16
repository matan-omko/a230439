import IndexOne.SimpleBasis

/-!
# Proper two-colourings of the classical Dynkin diagrams

A separated pair with every vertex active assigns each simple root
to exactly one row. The first row is a proper colouring and the second
is determined by it. The explicit colouring alternates along the path
and gives the two leaves at the D fork the same colour.
-/
namespace Seaweed.Standard
open Family

def ProperColoring (X : Family) (r : ℕ) (a : Composition (r+1)) : Prop :=
  ∀ i j : Fin r, adjacent X r i j → a i ≠ a j

theorem separated_all_iff (X : Family) (r : ℕ) (p : Pair r) :
    Separated X r p ∧ active r p = Set.univ ↔
      ProperColoring X r p.1 ∧ p.2 = fun i => !(p.1 i) := by
  constructor
  · rintro ⟨⟨h₁,h₂,h₃⟩,ha⟩
    have hb (i : Fin r) : p.2 i = !(p.1 i) := by
      have hi : p.1 i = false ∨ p.2 i = false := show i ∈ active r p by rw [ha]; trivial
      cases h : p.1 i
      · exact h₃ i h
      · exact hi.resolve_left (by simp [h])
    refine ⟨?_, funext hb⟩
    intro i j hij he
    cases h : p.1 i
    · exact h₁ i j h (he.symm.trans h) hij
    · exact h₂ i j (by rw [hb,h]; rfl) (by rw [hb,← he,h]; rfl) hij
  · rintro ⟨hc,hb⟩
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · exact fun i j hi hj h => hc i j h (hi.trans hj.symm)
    · intro i j hi hj h
      simp [hb] at hi hj
      exact hc i j h (hi.trans hj.symm)
    · intro i hi
      simp [hb,hi]
    · ext i
      simp [active,hb]

/-- The final fork vertex in D has the parity of the preceding leaf. -/
def color (X : Family) (r : ℕ) (i : Fin r) : Bool :=
  decide ((if X = .D ∧ i.val + 1 = r then i.val + 1 else i.val) % 2 = 1)

def colorPair (X : Family) (r : ℕ) : Pair r :=
  (color X r, fun i => !(color X r i))

theorem color_proper (X : Family) (r : ℕ) : ProperColoring X r (color X r) := by
  intro i j hij he
  simp only [color,decide_eq_decide] at he
  unfold adjacent at hij
  by_cases h : X = .D
  · simp only [h,if_true,true_and] at hij he
    split at he <;> split at he <;> omega
  · simp only [h,if_false,false_and] at hij he
    omega

theorem color_separated (X : Family) (r : ℕ) : Separated X r (colorPair X r) :=
  ((separated_all_iff X r _).mpr ⟨color_proper X r,rfl⟩).1

theorem color_all (X : Family) (r : ℕ) : active r (colorPair X r) = Set.univ :=
  ((separated_all_iff X r _).mpr ⟨color_proper X r,rfl⟩).2

end Seaweed.Standard
