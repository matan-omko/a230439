import IndexOne.BCDCoroot
import IndexOne.ReflectionProduct

/-! # Cartan coordinates and normalized cascade frames -/
noncomputable section
namespace Seaweed.Standard.Fold
open Module Family Seaweed.Classical

variable (K : Type) [Field K] (X : Family) {r : ℕ}

def midH (a : Row r) (i : Mid X a) : H K r := corH K X i.val.val

def coordinates (r : ℕ) : H K r →ₗ[K] (Fin r → K) where
  toFun := readVec K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def midα (a : Row r) (i : Mid X a) : Dual K (H K r) :=
  (root K X i.val.val).comp (coordinates K r)

theorem midα_apply (a : Row r) (i : Mid X a) (z : H K r) :
    midα K X a i z = root K X i.val.val (readVec K z) := rfl

private def cartForm (r : ℕ) : LinearMap.BilinForm K (H K r) :=
  LinearMap.mk₂ K
    (fun x y : H K r => ∑ i : Fin r, readVec K x i * readVec K y i)
    (fun _ _ _ => by simp only [readVec,LinearMap.add_apply,add_mul,Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [readVec,LinearMap.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum])
    (fun _ _ _ => by simp only [readVec,LinearMap.add_apply,mul_add,Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [readVec,LinearMap.smul_apply,smul_eq_mul,mul_left_comm,Finset.mul_sum])

private theorem cartForm_apply (x y : H K r) : cartForm K r x y = x (readVec K y) := by
  let b := Pi.basisFun K (Fin r)
  conv_rhs => rw [← b.sum_repr (readVec K y),map_sum]
  change (∑ i : Fin r, readVec K x i * readVec K y i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

private theorem cartForm_nondegenerate (r : ℕ) : (cartForm K r).Nondegenerate := by
  intro z hz
  apply (Pi.basisFun K (Fin r)).ext
  intro i
  have he := hz (coord K r i.val)
  rw [cartForm_apply] at he
  have hc : readVec K (coord K r i.val) = Pi.basisFun K (Fin r) i := by
    funext j
    simp [readVec,coord_apply,Pi.basisFun_apply,Pi.single_apply,eq_comm]
  rwa [hc] at he

def cartPair (r : ℕ) : H K r ≃ₗ[K] Dual K (H K r) :=
  (cartForm K r).toDual (cartForm_nondegenerate K r)

theorem cartPair_apply (x y : H K r) : cartPair K r x y = x (readVec K y) :=
  cartForm_apply K x y

theorem cartPair_sym (r : ℕ) : ∀ x y, cartPair K r x y = cartPair K r y x := by
  intro x y
  change (∑ i : Fin r, readVec K x i * readVec K y i) = ∑ i : Fin r, readVec K y i * readVec K x i
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem mid_pair (a : Row r) (i : Mid X a) :
    cartPair K r (midH K X a i) = coeff K X i.val.val • midα K X a i := by
  ext z
  rw [cartPair_apply,midH,corH,LinearMap.smul_apply]
  rfl

end Seaweed.Standard.Fold
