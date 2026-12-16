import IndexOne.BCDOpposite

/-! # Coroot normalization of the doubled root vectors -/
noncomputable section
namespace Seaweed.Standard.Fold
open Module Family Matrix Seaweed.Classical
variable (K : Type) [Field K] (X : Family) {r : ℕ}

def scale : Tag r → K
  | .tip _ => if X = .B then 2 else 1
  | _ => 1

def coeff : Tag r → K
  | .tip _ => if X = .B then 2 else if X = .C then 2⁻¹ else 1
  | _ => 1

def corH (t : Tag r) := coeff K X t • root K X t

variable [CharZero K]

theorem coeff_ne (t : Tag r) : coeff K X t ≠ 0 := by
  cases t <;> simp [coeff]; split_ifs <;> norm_num

theorem readVec_corH (t : Tag r) (ht : Valid X t) :
    readVec K (corH K X t) = cor K X t := by
  funext k
  cases t with
  | diff i j | plus i j =>
    simp [readVec,corH,coeff,root,coord_apply,cor,valAt,Pi.basisFun_apply,Pi.single_apply,
      eq_comm,apply_ite (Int.cast : ℤ → K)]
  | tip i =>
    change X = .B ∨ X = .C at ht
    rcases ht with rfl|rfl <;> by_cases h : k = i <;>
      simp [readVec,corH,coeff,root,coord_apply,cor,valAt,Pi.basisFun_apply,Pi.single_apply,
        h,eq_comm,smul_eq_mul]

theorem opposite (hx : X ≠ .A) (t : Tag r) (ht : Valid X t) :
    ⁅vec K X t,scale K X t • (vec K X t)ᵀ⁆ = hm K X (corH K X t) := by
  have h : hm K X (corH K X t) = ∑ k : Fin r, cor K X t k • diagonal K X r k := by
    rw [← readVec_corH K X t ht]
    rfl
  rw [h,lie_smul]
  cases t with
  | diff i j =>
    rw [opposite_diff K X hx i j ht]
    simp [scale,cor,valAt,sub_smul,ite_smul,Finset.sum_sub_distrib,apply_ite (Int.cast : ℤ → K)]
  | plus i j =>
    rw [opposite_plus K X hx i j ht]
    simp [scale,cor,valAt,add_smul,ite_smul,Finset.sum_add_distrib,apply_ite (Int.cast : ℤ → K)]
  | tip i =>
    rw [opposite_tip K X i ht]
    change X = .B ∨ X = .C at ht
    rcases ht with rfl|rfl <;>
      simp [scale,cor,valAt,ite_smul,apply_ite (Int.cast : ℤ → K)]

end Seaweed.Standard.Fold
