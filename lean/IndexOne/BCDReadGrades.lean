import IndexOne.BCDGrade
import IndexOne.BCDAction
import IndexOne.BCDDoubleBase

/-!
# Reading individual weights in the doubled Levi algebra

Commuting with a diagonal matrix multiplies every entry by the
difference of two diagonal values. At a root pivot that difference
is the root evaluated on the grading vector.
-/
noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix
variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}

private theorem hm_entry (z : H K r) (m : Mat K X r) (i j : Fin (size X r)) :
    ⁅hm K X z,m⁆ i j = (hm K X z i i - hm K X z j j) * m i j := by
  have h := span_diagonal K X r (hm K X z) (hm_mem K X z)
  rw [Ring.lie_def,Matrix.sub_apply]
  conv_lhs => rw [h, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [sub_mul,mul_comm (m i j)]

private theorem hm_bracket_read (z : H K r) (m : Mat K X r) :
    readH K X ⁅hm K X z,m⁆ = 0 := by
  simp [readH,hm_entry]

include hx
private theorem hm_read (z : H K r) (m : Mat K X r) (t : Tag r) (ht : Valid X t) :
    read K X ⁅hm K X z,m⁆ t = root K X t (readVec K z) * read K X m t := by
  have he : read K X (vec K X t) t = 1 := by rw [read_vec K X hx t t ht ht,if_pos rfl]
  have hv := congrArg (readAt K X t) (hm_action K X hx z t ht)
  rw [map_smul,smul_eq_mul] at hv
  change read K X ⁅hm K X z,vec K X t⁆ t =
    root K X t (readVec K z) * read K X (vec K X t) t at hv
  rw [he,mul_one] at hv
  obtain ⟨ha,hb⟩ := pivot_lt X hx t ht
  simp only [read,get,dif_pos (lt_trans ha hb),dif_pos hb,hm_entry] at he hv ⊢
  rw [he,mul_one] at hv
  rw [hv]

private theorem hm_read_neg (z : H K r) (m : Mat K X r) (t : Tag r) (ht : Valid X t) :
    read K X ⁅hm K X z,m⁆ᵀ t = -root K X t (readVec K z) * read K X mᵀ t := by
  have he : ⁅hm K X z,m⁆ᵀ = -⁅hm K X z,mᵀ⁆ := by
    rw [Ring.lie_def,transpose_sub,transpose_mul,transpose_mul,
      cartan_transpose (hm_mem K X z),Ring.lie_def,neg_sub]
  rw [he]
  change readAt K X t (-⁅hm K X z,mᵀ⁆) = _
  rw [map_neg,neg_mul]
  exact congrArg Neg.neg (hm_read K X hx z mᵀ t ht)


theorem read_grades (p : Pair r) (a : Grading K X p.1) (b : Grading K X p.2)
    (g x : Both K X p) (hfst : g.1.val = hm K X a.value)
    (hsnd : g.2.val = hm K X (-b.value)) :
    readAll K X p ⁅g,x⁆ = (0, (fun j => ((Sum.elim a.width b.width j : ℕ) : K) *
      (readAll K X p x).2.1 j), fun j => -((Sum.elim a.width b.width j : ℕ) : K) *
        (readAll K X p x).2.2 j) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change readH K X ⁅g.1.val,x.1.val⁆ = 0
    rw [hfst,hm_bracket_read]
  · change readH K X ⁅g.2.val,x.2.val⁆ = 0
    rw [hsnd,hm_bracket_read]
  · funext j
    rcases j with i|i
    · change read K X ⁅g.1.val,x.1.val⁆ i.val = (a.width i : K) * read K X x.1.val i.val
      rw [hfst,hm_read K X hx _ _ _ i.property.1,a.eval i]
    · change read K X ⁅g.2.val,x.2.val⁆ᵀ i.val = (b.width i : K) * read K X x.2.valᵀ i.val
      rw [hsnd,hm_read_neg K X hx _ _ _ i.property.1,
        show readVec K (-b.value) = -readVec K b.value from rfl,map_neg,b.eval i,neg_neg]
  · funext j
    rcases j with i|i
    · change read K X ⁅g.1.val,x.1.val⁆ᵀ i.val = -(a.width i : K) * read K X x.1.valᵀ i.val
      rw [hfst,hm_read_neg K X hx _ _ _ i.property.1,a.eval i]
    · change read K X ⁅g.2.val,x.2.val⁆ i.val = -(b.width i : K) * read K X x.2.val i.val
      rw [hsnd,hm_read K X hx _ _ _ i.property.1,
        show readVec K (-b.value) = -readVec K b.value from rfl,map_neg,b.eval i]

end Seaweed.Standard.Fold
