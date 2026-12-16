import IndexOne.BCDCoords
import IndexOne.BCDCut
import IndexOne.BCDGen

/-! # Extracting the allowed coordinates from an ambient matrix -/
noncomputable section
namespace Seaweed.Standard.Fold
open Family Module Matrix
variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ} (hr : X.startsAt ≤ r)
  (p : Pair r)

include hx hr
theorem expand [Fintype (Fin r ⊕ Signed X p)] (m : Mat K X r)
    (hm : m ∈ Submodule.span K (Set.range (basisVec K X p))) :
    (∑ i, evalAt K X p i m • basisVec K X p i) = m := by
  classical
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    simp only [eval_basis K X hx hr,ite_smul,zero_smul,one_smul,Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ,if_true]
  | zero => simp
  | add x y _ _ h g => simp only [map_add,add_smul,Finset.sum_add_distrib,h,g]
  | smul t x _ h =>
    simp only [map_smul,smul_assoc,← Finset.smul_sum,h]

theorem enabled (m : Sea K X p) (t : Tag r) (ht : Valid X t) :
    (read K X m.val t ≠ 0 → On X p.1 t) ∧ (read K X m.valᵀ t ≠ 0 → On X p.2 t) := by
  have hp := pivot_lt X hx t ht
  let i : Fin (size X r) := ⟨_,hp.1.trans hp.2⟩
  let j : Fin (size X r) := ⟨_,hp.2⟩
  have h (a : Row r) := pivot_level X hx hr a t ht
  have e (b : Mat K X r) : read K X b t = b i j := by
    rw [read,get,dif_pos (hp.1.trans hp.2),dif_pos hp.2]
  rw [e,e,transpose_apply]
  constructor
  · exact fun g => (h p.1).2.mp (le_antisymm (support K X hx hr p m g).1 (h p.1).1)
  · exact fun g => (h p.2).2.mp (le_antisymm (support K X hx hr p m g).2 (h p.2).1)

theorem restrict_span (m : Sea K X p)
    (ha : m.val ∈ Submodule.span K
      (Set.range (basisVec K X (r := r) (fun _ => false,fun _ => false)))) :
    m.val ∈ Submodule.span K (Set.range (basisVec K X p)) := by
  classical
  let q : Pair r := (fun _ => false,fun _ => false)
  rw [← expand K X hx hr q m.val ha]
  apply Submodule.sum_mem
  intro i _
  by_cases he : evalAt K X q i m.val = 0
  · rw [he,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  rcases i with i|x|x
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr (.inl ⟨_,x.property.1,(enabled K X hx hr p m x.val x.property.1).1 he⟩),rfl⟩
  · exact ⟨.inr (.inr ⟨_,x.property.1,(enabled K X hx hr p m x.val x.property.1).2 he⟩),rfl⟩

theorem basis_mem [CharZero K] (i : Fin r ⊕ Signed X p) :
    basisVec K X p i ∈ algebra K X r p := by
  rcases i with i|i|i
  · exact diagonal_mem K X r p i
  · exact vec_mem K X hx hr p i
  · exact Fold.neg_mem K X hx hr p i

end Seaweed.Standard.Fold
