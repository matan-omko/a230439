import IndexOne.BCDEmbed
import IndexOne.StandardSymmetric
import IndexOne.DoubleFormTrace

/-!
# The doubled classical seaweed is Lagrangian

Each block Levi is closed under conjugate transposition. Its trace
pairing is therefore nondegenerate. The difference of the two pairings
vanishes on the embedded seaweed because any two entries contributing
to a trace product must survive both block projections.
-/
noncomputable section
namespace Seaweed.Standard.Fold
open Module Family

variable (K : Type) [RCLike K] (X : Family) (hx : X ≠ .A) {r : ℕ} (hr : X.startsAt ≤ r) (p : Pair r)

private def firstRep : Both K X p →ₗ⁅K⁆ Mat K X r where
  toFun x := x.1.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private def secondRep : Both K X p →ₗ⁅K⁆ Mat K X r where
  toFun x := x.2.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

def doubleTrace : LinearMap.BilinForm K (Both K X p) :=
  DoubleForm.traceDifference (firstRep K X p) (secondRep K X p)

theorem doubleTrace_apply (x y : Both K X p) :
    doubleTrace K X p x y = (x.1.val * y.1.val).trace - (x.2.val * y.2.val).trace := rfl

theorem doubleTrace_invariant (x y z : Both K X p) :
    doubleTrace K X p ⁅x, y⁆ z = doubleTrace K X p x ⁅y, z⁆ :=
  DoubleForm.traceDifference_invariant (firstRep K X p) (secondRep K X p) x y z

theorem doubleTrace_nondegenerate : (doubleTrace K X p).Nondegenerate := by
  intro x hxx
  apply Prod.ext
  · apply tracePair_nondegenerate (algebra K X r (p.1,p.1))
      (conjTranspose_mem_equal K X r _ rfl)
    intro y
    have he := hxx (y,0)
    change (x.1.val * y.val).trace - (x.2.val * 0).trace = 0 at he
    simpa using he
  · apply tracePair_nondegenerate (algebra K X r (p.2,p.2))
      (conjTranspose_mem_equal K X r _ rfl)
    intro y
    have he := hxx (0,y)
    change (x.1.val * 0).trace - (x.2.val * y.val).trace = 0 at he
    simpa using he

include hx hr

theorem finrank_sea :
    finrank K (Sea K X p) = r + Nat.card (Pos X p.1) + Nat.card (Pos X p.2) := by
  classical
  rw [finrank_eq_card_basis (ordered K X hx hr p (Equiv.refl _))]
  simp [Signed, Nat.card_eq_fintype_card, Nat.add_assoc]

theorem double_dimension : finrank K (Both K X p) = 2 * finrank K (Sea K X p) := by
  rw [finrank_prod, finrank_sea K X hx hr p]
  change finrank K (Sea K X (p.1,p.1)) + finrank K (Sea K X (p.2,p.2)) = _
  rw [finrank_sea K X hx hr, finrank_sea K X hx hr]
  dsimp only
  omega

/-- A nonzero contribution to the trace uses both orientations of a
matrix entry. Both orientations must then lie in each block Levi. -/
theorem trace_clip_mul_clip (a : Row r) (ha : a = p.1 ∨ a = p.2) (x y : Sea K X p) :
    (clip K X a x.val * clip K X a y.val).trace = (x.val * y.val).trace := by
  rw [← clip_mul K X hx hr p ha]
  apply Finset.sum_congr rfl
  exact fun i _ => clip_eq K X a _ rfl

theorem embed_isotropic (x y : Sea K X p) :
    doubleTrace K X p (embed K X hx hr p x) (embed K X hx hr p y) = 0 := by
  rw [doubleTrace_apply, embed_fst, embed_fst, embed_snd, embed_snd,
    trace_clip_mul_clip K X hx hr p _ (.inl rfl), trace_clip_mul_clip K X hx hr p _ (.inr rfl), sub_self]

/-- Every classical pair yields a Lagrangian Lie embedding into its doubled Levi. -/
theorem lagrangian : Kirillov.Lagrangian (embed K X hx hr p) (doubleTrace K X p) :=
  ⟨embed_injective K X hx hr p, doubleTrace_nondegenerate K X p, doubleTrace_invariant K X p,
    embed_isotropic K X hx hr p, double_dimension K X hx hr p⟩

end Seaweed.Standard.Fold
