import IndexOne.BCDRead
import IndexOne.BCDAction
import IndexOne.StandardCartanBase

/-! # The diagonal blocks of the doubled Levi in Cartan coordinates -/
noncomputable section
namespace Seaweed.Standard.Fold
open Family Module Matrix

variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}

def liftH (a : Row r) (u : H K r) : Levi K X a :=
  ⟨hm K X u, Submodule.sum_mem (algebra K X r (a,a)).toSubmodule fun i _ =>
    Submodule.smul_mem (algebra K X r (a,a)).toSubmodule _ (diagonal_mem K X r (a,a) i)⟩

theorem liftH_zero (a : Row r) : liftH K X a 0 = 0 := by
  apply Subtype.ext
  change hm K X (0 : H K r) = 0
  simp [hm]

include hx in
theorem readH_hm (z : H K r) : readH K X (hm K X z) = z := by
  apply (Pi.basisFun K (Fin r)).ext
  intro i
  have hi : i.val < size X r := by cases X <;> simp [size] <;> omega
  rw [readH_basis,get,dif_pos hi,dif_pos hi]
  have h := diagCoord_hm K X hx z i
  rw [diagCoord,dif_pos hi] at h
  exact h

include hx in
theorem read_hm (z : H K r) (t : Tag r) (ht : Valid X t) :
    read K X (hm K X z) t = 0 := by
  have h (i : Fin r) : readAt K X t (diagonal K X r i) = 0 :=
    read_diag K X hx t ht i
  change readAt K X t (hm K X z) = 0
  simp [hm,map_sum,map_smul,h]

include hx in
theorem readAll_lift (p : Pair r) (u v : H K r) :
    readAll K X p (liftH K X p.1 u,liftH K X p.2 v) = ((u,v),0) := by
  refine Prod.ext (Prod.ext (readH_hm K X hx u) (readH_hm K X hx v)) (Prod.ext ?_ ?_) <;>
    funext i <;> rcases i with i|i
  · exact read_hm K X hx u i.val i.property.1
  · change read K X (hm K X v)ᵀ i.val = 0
    rw [cartan_transpose (hm_mem K X v)]
    exact read_hm K X hx v i.val i.property.1
  · change read K X (hm K X u)ᵀ i.val = 0
    rw [cartan_transpose (hm_mem K X u)]
    exact read_hm K X hx u i.val i.property.1
  · exact read_hm K X hx v i.val i.property.1

variable [CharZero K] (hr : X.startsAt ≤ r) (p : Pair r)

theorem cartan_lift (u v : H K r) :
    (coords K X hx hr p).symm ((u,v),0) = (liftH K X p.1 u,liftH K X p.2 v) := by
  apply (coords K X hx hr p).injective
  rw [LinearEquiv.apply_symm_apply,coords_apply,readAll_lift K X hx]

theorem cartan_fst (u v : H K r) :
    ((coords K X hx hr p).symm ((u,v),0)).1.val = hm K X u := by
  rw [cartan_lift]
  rfl

theorem cartan_snd (u v : H K r) :
    ((coords K X hx hr p).symm ((u,v),0)).2.val = hm K X v := by
  rw [cartan_lift]
  rfl

theorem cartan_abelian (x y : H K r × H K r) :
    ⁅(coords K X hx hr p).symm (x,0),(coords K X hx hr p).symm (y,0)⁆ = 0 := by
  rcases x with ⟨u,v⟩
  rcases y with ⟨s,t⟩
  rw [cartan_lift,cartan_lift]
  have h (z w : H K r) : ⁅hm K X z,hm K X w⁆ = 0 :=
    span_commute K X r _ _ (hm_mem K X z) (hm_mem K X w)
  exact Prod.ext (Subtype.ext (h u s)) (Subtype.ext (h v t))

end Seaweed.Standard.Fold
