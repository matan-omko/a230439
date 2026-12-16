import IndexOne.BCDArc
import IndexOne.BCDTail
import IndexOne.BCDPieces
import IndexOne.BCDPath
import IndexOne.BCDLiteral
import IndexOne.BCDRoot

/-!
# The cascade partition on an arbitrary row

The earliest nonorthogonal center is unique. Its root difference
determines the partner uniquely, so the existence proofs on the
intervals and tails assemble to a permutation with no arbitrary matching.
-/
noncomputable section
namespace Seaweed.Standard.Fold
open Family
variable (K : Type) [Field K] [CharZero K] (X : Family) (hx : X ≠ .A)
    {r : ℕ} (hr : X.startsAt ≤ r) (a : Row r)

theorem twist_D : twist X a = true → X = .D := by
  unfold twist
  split <;> simp_all

include hx in
theorem pieces : Pieces K X (InRow X a) (Center X a) :=
  pieces_union K X a
    (arc_pieces K X hx _ 0 _ (twist_D X a) (by simpa using chunks_le X a))
    (tail_pieces K X hx _)

include hx in
theorem orthogonal : Orthogonal X (Center X a) :=
  orthogonal_union X a
    (arc_orth X hx _ 0 _ (twist_D X a) (by simpa using chunks_le X a))
    (tail_orth X hx _)

include hx hr in
theorem good_exists (x : Off X a) :
    ∃ y : Off X a, ∃ c : Mid X a,
      Good K X (Center X a) x.val.val y.val.val c.val.val := by
  obtain ⟨y,c,hy,hn,h⟩ := pieces K X hx a x.val.val
    ((inRow_iff X hx hr a _).mpr x.val.property) x.property
  have hc := center_mem X hx hr a c h.1
  exact ⟨⟨⟨_,(inRow_iff X hx hr a _).mp hy⟩,hn⟩,
    ⟨⟨_,(inRow_iff X hx hr a _).mp hc⟩,h.1⟩,h⟩

def other (x : Off X a) := (good_exists K X hx hr a x).choose

def owner (x : Off X a) := (good_exists K X hx hr a x).choose_spec.choose

theorem matching (x : Off X a) :
    Good K X (Center X a) x.val.val (other K X hx hr a x).val.val
      (owner K X hx hr a x).val.val :=
  (good_exists K X hx hr a x).choose_spec.choose_spec

omit [CharZero K] in
theorem unique_center {t u v c d : Tag r}
    (h : Good K X (Center X a) t u c) (g : Good K X (Center X a) t v d) : c = d := by
  by_contra hn
  rcases le_total (lvl c) (lvl d) with hl|hl
  · have hz := g.2.2.2.1 c h.1 hl hn
    have he := h.2.1
    omega
  · have hz := h.2.2.2.1 d g.1 hl (Ne.symm hn)
    have he := g.2.1
    omega

theorem other_other : Function.Involutive (other K X hx hr a) := by
  intro x
  have h := (matching K X hx hr a x).symm
  have g := matching K X hx hr a (other K X hx hr a x)
  have he := g.2.2.2.2.2.1
  rw [unique_center K X a g h, ← h.2.2.2.2.2.1] at he
  exact Subtype.ext (Subtype.ext (root_injective K X
    (other K X hx hr a (other K X hx hr a x)).val.property.1 x.val.property.1
    (add_left_cancel he)))

def partner : Equiv.Perm (Off X a) :=
  (other_other K X hx hr a).toPerm

end Seaweed.Standard.Fold
