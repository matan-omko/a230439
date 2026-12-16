import IndexOne.LineCoords
import IndexOne.LineNorm
import IndexOne.LineRootTriples

/-!
# Mirrored intervals supply the opposite-root triples on both Levi factors

Each pair of opposite interval matrices gives the required Cartan
element. The action on the two opposite root spaces has opposite sign.
-/
noncomputable section
namespace Seaweed.Standard.Line
open Family

section
variable (K : Type) [Field K] [CharZero K] {r : ℕ} (p : Pair r)

theorem cartan_lift (u v : H K r) :
    (coords K p).symm ((u,v),0) = (liftH K p.1 u,liftH K p.2 v) := by
  apply (coords K p).injective
  rw [LinearEquiv.apply_symm_apply,coords_apply,readAll_lift]

theorem cartan_fst (u v : H K r) :
    ((coords K p).symm ((u,v),0)).1.val = hm K u := by
  rw [cartan_lift]
  rfl

theorem cartan_snd (u v : H K r) :
    ((coords K p).symm ((u,v),0)).2.val = hm K v := by
  rw [cartan_lift]
  rfl

theorem cartan_abelian (x y : H K r × H K r) :
    ⁅(coords K p).symm (x,0),(coords K p).symm (y,0)⁆ = 0 := by
  rcases x with ⟨u,v⟩
  rcases y with ⟨s,t⟩
  rw [cartan_lift,cartan_lift]
  exact Prod.ext (Subtype.ext (hm_comm K u s)) (Subtype.ext (hm_comm K v t))

end

section
variable (K : Type) [RCLike K] {r : ℕ} (p : Pair r)

theorem triples :
    Transverse.HasTriples (coords K p) (midH K p.1) (midα K p.1) (midH K p.2) (midα K p.2) := by
  constructor
  · intro i
    refine ⟨(upMid K p.1 i,0),(downMid K p.1 i,0),?_,?_,?_⟩
    · rw [cartan_lift,liftH_zero]
      exact Prod.ext (mid_bracket K p.1 i) (lie_self _)
    · intro a b
      rw [cartan_lift,Prod.smul_mk,smul_zero]
      exact Prod.ext (mid_up K p.1 i a) (lie_zero _)
    · intro a b
      rw [cartan_lift,Prod.smul_mk,smul_zero]
      exact Prod.ext (mid_down K p.1 i a) (lie_zero _)
  · intro i
    refine ⟨(0,upMid K p.2 i),(0,downMid K p.2 i),?_,?_,?_⟩
    · rw [cartan_lift,liftH_zero]
      exact Prod.ext (lie_self _) (mid_bracket K p.2 i)
    · intro a b
      rw [cartan_lift,Prod.smul_mk,smul_zero]
      exact Prod.ext (lie_zero _) (mid_up K p.2 i b)
    · intro a b
      rw [cartan_lift,Prod.smul_mk,smul_zero]
      exact Prod.ext (lie_zero _) (mid_down K p.2 i b)

end

end Seaweed.Standard.Line
end
