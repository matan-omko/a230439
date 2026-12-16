import IndexOne.BCDReadGrades
import IndexOne.BCDPartners
import IndexOne.BCDCartan

/-!
# A positive grading for the two folded Levi factors

The second component takes the opposite sign because its negative
root spaces occur in the positive half of the doubled coordinates.
-/
noncomputable section
namespace Seaweed.Standard.Fold
open Family
variable (K : Type) [Field K] [CharZero K] (X : Family) (hx : X ≠ .A)
    {r : ℕ} (hr : X.startsAt ≤ r) (p : Pair r)

def rowGrade (a : Row r) : Grading K X a :=
  grading K X a hx hr (pieces K X hx a) (orthogonal X hx a)

def degree : Signed X p → ℕ :=
  Sum.elim (rowGrade K X hx hr p.1).width (rowGrade K X hx hr p.2).width

theorem degree_pos : ∀ j, 0 < degree K X hx hr p j := by
  rintro (j|j)
  · exact (rowGrade K X hx hr p.1).pos j
  · exact (rowGrade K X hx hr p.2).pos j

def grade : Both K X p :=
  (coords K X hx hr p).symm
    (((rowGrade K X hx hr p.1).value,-(rowGrade K X hx hr p.2).value),0)

theorem first_mem : (coords K X hx hr p (grade K X hx hr p)).1.1 ∈ X.spans K r p.1 := by
  rw [grade,LinearEquiv.apply_symm_apply]
  exact (rowGrade K X hx hr p.1).mem

theorem second_mem : (coords K X hx hr p (grade K X hx hr p)).1.2 ∈ X.spans K r p.2 := by
  rw [grade,LinearEquiv.apply_symm_apply]
  exact Submodule.neg_mem _ (rowGrade K X hx hr p.2).mem

theorem grades (x : Both K X p) : coords K X hx hr p ⁅grade K X hx hr p,x⁆ =
      (0, (fun j => (degree K X hx hr p j : K) * (coords K X hx hr p x).2.1 j),
        fun j => -(degree K X hx hr p j : K) * (coords K X hx hr p x).2.2 j) := by
  exact read_grades K X hx p (rowGrade K X hx hr p.1) (rowGrade K X hx hr p.2)
    (grade K X hx hr p) x (cartan_fst K X hx hr p _ _) (cartan_snd K X hx hr p _ _)

end Seaweed.Standard.Fold
