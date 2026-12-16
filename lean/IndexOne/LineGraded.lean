import IndexOne.LineNorm
import IndexOne.LineGrade
import IndexOne.LineTriples
import IndexOne.LineCoords

/-!
# Opposite gradings for the two type A blocks

The signed edges read the upper triangle in the first block and the lower
triangle in the second. Negating the second grading therefore gives positive
weights on the signed edges and negative weights on their reverses.
-/

noncomputable section
namespace Seaweed.Standard.Line
open Family Seaweed.Classical

variable {r : ℕ}

def degree (p : Pair r) : Signed p → ℕ :=
  Sum.elim (fun i => 2 * (i.val.2.val - i.val.1.val))
    (fun i => 2 * (i.val.2.val - i.val.1.val))

theorem degree_pos (p : Pair r) : ∀ i, 0 < degree p i := by
  rintro (i|i) <;> exact Nat.mul_pos (by decide) (Nat.sub_pos_of_lt i.property.1)

variable (K : Type) [RCLike K]

private theorem hm_bracket_entry (u : H K r) (m : Mat K .A r) (i j : V r) :
    ⁅hm K u,m⁆ i j = (entry K u i - entry K u j) * m i j := by
  rw [Ring.lie_def,hm,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    sub_mul,mul_comm (m i j)]

private theorem hm_bracket_read (u : H K r) (m : Mat K .A r) :
    readH K ⁅hm K u,m⁆ = 0 := by
  simp [readH,hm_bracket_entry]

private theorem entry_negated (u : H K r) (i : V r) :
    entry K (-u) i = -entry K u i := (getEntry K i).map_neg u

private theorem read_grades (p : Pair r) (g x : Both K p)
    (hfst : g.1.val = hm K (grading K p.1)) (hsnd : g.2.val = hm K (-grading K p.2)) :
    readAll K p ⁅g,x⁆ = (0, (fun j => (degree p j : K) * (readAll K p x).2.1 j),
      fun j => -(degree p j : K) * (readAll K p x).2.2 j) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change readH K ⁅g.1.val,x.1.val⁆ = 0
    rw [hfst,hm_bracket_read]
  · change readH K ⁅g.2.val,x.2.val⁆ = 0
    rw [hsnd,hm_bracket_read]
  · funext j
    rcases j with i|i
    · change ⁅g.1.val,x.1.val⁆ i.val.1 i.val.2 = _ * x.1.val i.val.1 i.val.2
      rw [hfst,hm_bracket_entry,grading_diff K p.1 i]
      rfl
    · change ⁅g.2.val,x.2.val⁆ i.val.2 i.val.1 = _ * x.2.val i.val.2 i.val.1
      rw [hsnd,hm_bracket_entry,entry_negated,entry_negated,neg_sub_neg,grading_diff K p.2 i]
      rfl
  · funext j
    rcases j with i|i
    · change ⁅g.1.val,x.1.val⁆ i.val.2 i.val.1 = _ * x.1.val i.val.2 i.val.1
      rw [hfst,hm_bracket_entry,← neg_sub,grading_diff K p.1 i]
      rfl
    · change ⁅g.2.val,x.2.val⁆ i.val.1 i.val.2 = _ * x.2.val i.val.1 i.val.2
      rw [hsnd,hm_bracket_entry,entry_negated,entry_negated,neg_sub_neg,← neg_sub,
        grading_diff K p.2 i]
      rfl

def grade (p : Pair r) : Both K p :=
  (coords K p).symm ((grading K p.1,-grading K p.2),0)

theorem first_mem (p : Pair r) :
    (coords K p (grade K p)).1.1 ∈ spanA K r p.1 := by
  rw [grade,LinearEquiv.apply_symm_apply]
  exact grading_mem K _

theorem second_mem (p : Pair r) :
    (coords K p (grade K p)).1.2 ∈ spanA K r p.2 := by
  rw [grade,LinearEquiv.apply_symm_apply]
  exact Submodule.neg_mem _ (grading_mem K _)

theorem grades (p : Pair r) (x : Both K p) :
    coords K p ⁅grade K p,x⁆ =
      (0, (fun j => (degree p j : K) * (coords K p x).2.1 j),
        fun j => -(degree p j : K) * (coords K p x).2.2 j) := by
  exact read_grades K p (grade K p) x (cartan_fst K p _ _) (cartan_snd K p _ _)

end Seaweed.Standard.Line
