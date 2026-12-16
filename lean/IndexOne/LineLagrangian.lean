import IndexOne.LineEmbed
import IndexOne.StandardSymmetric
import IndexOne.DoubleFormTrace

/-!
# The doubled type A seaweed is Lagrangian

Each block Levi is closed under conjugate transposition. Its trace
pairing is therefore nondegenerate. The difference of the two pairings
vanishes on the embedded seaweed because any two entries contributing
to a trace product must survive both block projections.
-/
noncomputable section
namespace Seaweed.Standard.Line
open Module Family

variable (K : Type) [RCLike K] {r : ℕ} (p : Pair r)

private def firstRep : Both K p →ₗ⁅K⁆ Mat K .A r where
  toFun x := x.1.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private def secondRep : Both K p →ₗ⁅K⁆ Mat K .A r where
  toFun x := x.2.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

def doubleTrace : LinearMap.BilinForm K (Both K p) :=
  DoubleForm.traceDifference (firstRep K p) (secondRep K p)

theorem doubleTrace_apply (x y : Both K p) :
    doubleTrace K p x y = (x.1.val * y.1.val).trace - (x.2.val * y.2.val).trace := rfl

theorem doubleTrace_invariant (x y z : Both K p) :
    doubleTrace K p ⁅x, y⁆ z = doubleTrace K p x ⁅y, z⁆ :=
  DoubleForm.traceDifference_invariant (firstRep K p) (secondRep K p) x y z

theorem doubleTrace_nondegenerate : (doubleTrace K p).Nondegenerate := by
  intro x hx
  apply Prod.ext
  · apply tracePair_nondegenerate (algebra K .A r (p.1,p.1))
      (conjTranspose_mem_equal K .A r _ rfl)
    intro y
    have he := hx (y,0)
    change (x.1.val * y.val).trace - (x.2.val * 0).trace = 0 at he
    simpa using he
  · apply tracePair_nondegenerate (algebra K .A r (p.2,p.2))
      (conjTranspose_mem_equal K .A r _ rfl)
    intro y
    have he := hx (0,y)
    change (x.1.val * 0).trace - (x.2.val * y.val).trace = 0 at he
    simpa using he

theorem finrank_sea :
    finrank K (Sea K p) = r + Nat.card (Edge p.1) + Nat.card (Edge p.2) := by
  classical
  rw [finrank_eq_card_basis (ordered K p (Equiv.refl _))]
  simp [Signed, Nat.card_eq_fintype_card, Nat.add_assoc]

theorem double_dimension : finrank K (Both K p) = 2 * finrank K (Sea K p) := by
  rw [finrank_prod, finrank_sea K p]
  change finrank K (Sea K (p.1,p.1)) + finrank K (Sea K (p.2,p.2)) = _
  rw [finrank_sea, finrank_sea]
  dsimp only
  omega

/-- A nonzero contribution to the trace uses both orientations of a
matrix entry. Both orientations must then lie in each block Levi. -/
theorem trace_clip_mul_clip (a : Row r) (ha : a = p.1 ∨ a = p.2) (x y : Sea K p) :
    (clip K a x.val * clip K a y.val).trace = (x.val * y.val).trace := by
  rw [← clip_mul K p ha]
  apply Finset.sum_congr rfl
  exact fun i _ => clip_eq K a _ (linked.refl a i)

theorem embed_isotropic (x y : Sea K p) :
    doubleTrace K p (embed K p x) (embed K p y) = 0 := by
  rw [doubleTrace_apply, embed_fst, embed_fst, embed_snd, embed_snd,
    trace_clip_mul_clip K p _ (.inl rfl), trace_clip_mul_clip K p _ (.inr rfl), sub_self]

/-- Every type A pair yields a Lagrangian Lie embedding into its doubled Levi. -/
theorem lagrangian : Kirillov.Lagrangian (embed K p) (doubleTrace K p) :=
  ⟨embed_injective K p, doubleTrace_nondegenerate K p, doubleTrace_invariant K p,
    embed_isotropic K p, double_dimension K p⟩

end Seaweed.Standard.Line
