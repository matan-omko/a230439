import IndexOne.BCDForm
import IndexOne.BCDBasis

/-!
# Orthogonal and symplectic seaweeds as block parabolic intersections

The ambient equation is MᵀJ + JM = 0.  Above each level cut take the
span of the corresponding coordinate vectors.  Preservation of this
flag allows an entry in position ij precisely if the row level is at
least the column level.  Negating all levels gives the opposite flag.
The levels on reflected positions have opposite signs.  In type D
the final two simple roots control the last coordinate by the difference
of their cut indicators.  Thus exchanging a single omitted fork node
exchanges the two reflected choices for the maximal isotropic subspace.
-/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix

variable (K : Type) [Field K] (X : Family) {r : ℕ}

private theorem below_mul (w : Point X r → ℤ) {m n : Mat K X r}
    (hm : ∀ i j, w i < w j → m i j = 0) (hn : ∀ i j, w i < w j → n i j = 0)
    {i j} (h : w i < w j) : (m * n) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge (w i) (w k) with he|he
  · rw [hm i k he,zero_mul]
  · rw [hn k j (he.trans_lt h),mul_zero]

/-- Matrices satisfying the form equation and preserving the level flag. -/
def flagAlgebra (w : Point X r → ℤ) : LieSubalgebra K (Mat K X r) where
  carrier := {m | Skew K X m ∧ ∀ i j, w i < w j → m i j = 0}
  zero_mem' := ⟨by simp [Skew],fun _ _ _ => rfl⟩
  add_mem' := by
    rintro m n ⟨hm,hu⟩ ⟨hn,hv⟩
    refine ⟨by rw [Skew,map_add,hm,hn,neg_add,add_comm],fun i j h => ?_⟩
    rw [Matrix.add_apply,hu i j h,hv i j h,add_zero]
  smul_mem' := by
    rintro c m ⟨hm,hu⟩
    refine ⟨by rw [Skew,map_smul,hm,smul_neg],fun i j h => ?_⟩
    rw [Matrix.smul_apply,hu i j h,smul_zero]
  lie_mem' := by
    rintro m n ⟨hm,hu⟩ ⟨hn,hv⟩
    refine ⟨skew_lie K X hm hn,fun i j h => ?_⟩
    rw [Ring.lie_def,Matrix.sub_apply,below_mul K X w hu hv h,below_mul K X w hv hu h,sub_self]

def upperParabolic (a : Row r) : LieSubalgebra K (Mat K X r) :=
  flagAlgebra K X (fun i => lv X a i.val)

def lowerParabolic (a : Row r) : LieSubalgebra K (Mat K X r) :=
  flagAlgebra K X (fun i => -lv X a i.val)

theorem mem_flagAlgebra (w : Point X r → ℤ) (m : Mat K X r) :
    m ∈ flagAlgebra K X w ↔
      mᵀ * formM K X r + formM K X r * m = 0 ∧
      ∀ i j, m i j ≠ 0 → w j ≤ w i := by
  change (Skew K X m ∧ ∀ i j, w i < w j → m i j = 0) ↔ _
  rw [skew_iff_form]
  refine and_congr_right (fun _ => ⟨fun h i j hn => le_of_not_gt (fun g => hn (h i j g)),
    fun h i j hg => ?_⟩)
  by_contra hn
  exact not_le_of_gt hg (h i j hn)

theorem mem_upperParabolic (a : Row r) (m : Mat K X r) :
    m ∈ upperParabolic K X a ↔
      mᵀ * formM K X r + formM K X r * m = 0 ∧
      ∀ i j, m i j ≠ 0 → lv X a j.val ≤ lv X a i.val :=
  mem_flagAlgebra K X _ m

theorem mem_lowerParabolic (a : Row r) (m : Mat K X r) :
    m ∈ lowerParabolic K X a ↔
      mᵀ * formM K X r + formM K X r * m = 0 ∧
      ∀ i j, m i j ≠ 0 → lv X a i.val ≤ lv X a j.val := by
  simp only [lowerParabolic,mem_flagAlgebra,neg_le_neg_iff]

variable (hx : X ≠ .A) (hr : X.startsAt ≤ r)
include hx hr

private theorem enabled_by_flag (p : Pair r) (m : Mat K X r)
    (hs : ∀ i j, m i j ≠ 0 → lv X p.1 i.val ≤ lv X p.1 j.val ∧
      lv X p.2 j.val ≤ lv X p.2 i.val) (t : Tag r) (ht : Valid X t) :
    (read K X m t ≠ 0 → On X p.1 t) ∧ (read K X mᵀ t ≠ 0 → On X p.2 t) := by
  have hp := pivot_lt X hx t ht
  let i : Fin (size X r) := ⟨_,hp.1.trans hp.2⟩
  let j : Fin (size X r) := ⟨_,hp.2⟩
  have h (a : Row r) := pivot_level X hx hr a t ht
  have e (b : Mat K X r) : read K X b t = b i j := by
    rw [read,get,dif_pos (hp.1.trans hp.2),dif_pos hp.2]
  rw [e,e,transpose_apply]
  constructor
  · exact fun g => (h p.1).2.mp (le_antisymm (hs i j g).1 (h p.1).1)
  · exact fun g => (h p.2).2.mp (le_antisymm (hs j i g).2 (h p.2).1)

variable [CharZero K]

theorem mem_iff (p : Pair r) (m : Mat K X r) :
    m ∈ algebra K X r p ↔
      mᵀ * formM K X r + formM K X r * m = 0 ∧
      ∀ i j, m i j ≠ 0 → lv X p.1 i.val ≤ lv X p.1 j.val ∧
        lv X p.2 j.val ≤ lv X p.2 i.val := by
  classical
  constructor
  · intro h
    exact ⟨(skew_iff_form K X m).mp (sea_skew K X hx hr p ⟨m,h⟩),
      fun _ _ e => support K X hx hr p ⟨m,h⟩ e⟩
  rintro ⟨hf,hs⟩
  let q : Pair r := (fun _ => false,fun _ => false)
  have h := (ambient_iff_form K X hx m).mpr hf
  change m ∈ (algebra K X r p).toSubmodule
  rw [← span_eq K X hx hr p,← expand K X hx hr q m h]
  apply Submodule.sum_mem
  intro i _
  by_cases he : evalAt K X q i m = 0
  · rw [he,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  rcases i with i|x|x
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr (.inl ⟨_,x.property.1,
      (enabled_by_flag K X hx hr p m hs x.val x.property.1).1 he⟩),rfl⟩
  · exact ⟨.inr (.inr ⟨_,x.property.1,
      (enabled_by_flag K X hx hr p m hs x.val x.property.1).2 he⟩),rfl⟩

/-- In the conventional parabolic order the first row supplies the negative roots. -/
theorem intersection_eq (a b : Row r) :
    upperParabolic K X a ⊓ lowerParabolic K X b = algebra K X r (b,a) := by
  apply LieSubalgebra.ext
  intro m
  rw [LieSubalgebra.mem_inf,mem_upperParabolic,mem_lowerParabolic,mem_iff K X hx hr]
  exact ⟨fun h => ⟨h.1.1,fun i j he => ⟨h.2.2 i j he,h.1.2 i j he⟩⟩,
    fun h => ⟨⟨h.1,fun i j he => (h.2 i j he).2⟩,⟨h.1,fun i j he => (h.2 i j he).1⟩⟩⟩

end Seaweed.Standard.Fold
