import IndexOne.BCDFlags
import IndexOne.BCDLevels

/-! # Self-dual flags for the split forms

For integral antisymmetric weights the orthogonal complement of the
level-`t` subspace is the level-`1 - t` subspace. Thus all positive
steps are totally isotropic. This holds for both signs of the level
function, including the two choices at the D fork.
-/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix

variable (K : Type) [Field K] (X : Family) {r : ℕ}

theorem form_mulVec (y : Point X r → K) (i : Point X r) :
    (formM K X r *ᵥ y) i = eps K X i * y i.rev := by
  simp only [mulVec,dotProduct]
  rw [Finset.sum_eq_single_of_mem i.rev (Finset.mem_univ _)]
  · simp [formM]
  · intro j _ hj
    simp [formM,hj.symm]

theorem flag_orthogonal (w : Point X r → ℤ) (hw : ∀ i, w i.rev = -w i) (t : ℤ)
    (y : Point X r → K) :
    y ∈ flag K X w (1 - t) ↔ ∀ x ∈ flag K X w t, x ⬝ᵥ (formM K X r *ᵥ y) = 0 := by
  constructor
  · intro hy x h
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : w i < t
    · rw [h i hi,zero_mul]
    · rw [form_mulVec,hy i.rev (by rw [hw]; omega),mul_zero,mul_zero]
  · intro h i hi
    have hx : Pi.single i.rev (1 : K) ∈ flag K X w t := by
      intro j hj
      exact Pi.single_eq_of_ne (show j ≠ i.rev by rintro rfl; rw [hw] at hj; omega) _
    have he := h _ hx
    rw [single_dotProduct,one_mul,form_mulVec,Fin.rev_rev] at he
    have hn : eps K X i.rev ≠ 0 := by unfold eps; split <;> simp
    exact (mul_eq_zero.mp he).resolve_left hn

theorem flag_isotropic (w : Point X r → ℤ) (hw : ∀ i, w i.rev = -w i) (t : ℤ) (ht : 0 < t)
    {x y : Point X r → K} (h : x ∈ flag K X w t) (hy : y ∈ flag K X w t) :
    x ⬝ᵥ (formM K X r *ᵥ y) = 0 :=
  (flag_orthogonal K X w hw t y).mp
    (flag_antitone K X w (show 1 - t ≤ t by omega) hy) _ h

theorem upper_flag_isotropic (hx : X ≠ .A) (a : Row r) (t : ℤ) (ht : 0 < t)
    {x y : Point X r → K} (h : x ∈ flag K X (fun i => lv X a i.val) t)
    (hy : y ∈ flag K X (fun i => lv X a i.val) t) :
    x ⬝ᵥ (formM K X r *ᵥ y) = 0 :=
  flag_isotropic K X (fun i => lv X a i.val) (lv_rev X hx a) t ht h hy

theorem lower_flag_isotropic (hx : X ≠ .A) (a : Row r) (t : ℤ) (ht : 0 < t)
    {x y : Point X r → K} (h : x ∈ flag K X (fun i => -lv X a i.val) t)
    (hy : y ∈ flag K X (fun i => -lv X a i.val) t) :
    x ⬝ᵥ (formM K X r *ᵥ y) = 0 :=
  flag_isotropic K X (fun i => -lv X a i.val)
    (fun i => congrArg Neg.neg (lv_rev X hx a i)) t ht h hy

end Seaweed.Standard.Fold
