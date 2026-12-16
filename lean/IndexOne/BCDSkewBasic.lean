import IndexOne.BCDBase

/-! # Orthogonal and symplectic adjoints in the reflected coordinates

The order of the second half of the coordinates is reversed.  The
anti-diagonal form is symmetric for B, D and alternating for C. -/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix

abbrev Point (X : Family) (r : ℕ) := Fin (size X r)

variable (K : Type) [Field K] (X : Family) {r : ℕ}

def eps (i : Point X r) : K := if X = .C ∧ r ≤ i.val then -1 else 1

theorem eps_sq (i : Point X r) : eps K X i * eps K X i = 1 := by
  unfold eps
  split <;> simp

theorem eps_rev (i : Point X r) :
    eps K X i.rev = if X = .C then - eps K X i else eps K X i := by
  by_cases h : X = .C
  · subst X
    have hi := i.isLt
    simp only [eps,size,Fin.val_rev,if_true,true_and] at *
    split <;> split <;> first | omega | simp
  · simp [eps,h]

theorem eps_rev_prod (i j : Point X r) :
    eps K X i.rev * eps K X j.rev = eps K X i * eps K X j := by
  rw [eps_rev,eps_rev]
  split <;> simp

def adj (r : ℕ) : Mat K X r →ₗ[K] Mat K X r where
  toFun m := Matrix.of fun i j => (eps K X (r := r) i * eps K X (r := r) j) * m j.rev i.rev
  map_add' m n := by ext i j; simp [mul_add]
  map_smul' t m := by ext i j; simp [mul_left_comm]

theorem adj_apply (m : Mat K X r) (i j : Point X r) :
    adj K X r m i j = eps K X i * eps K X j * m j.rev i.rev := rfl

theorem adj_adj (m : Mat K X r) : adj K X r (adj K X r m) = m := by
  ext i j
  rw [adj_apply,adj_apply,eps_rev_prod,Fin.rev_rev,Fin.rev_rev]
  have e : eps K X i * eps K X j * (eps K X j * eps K X i) = 1 := by
    rw [← mul_assoc,mul_assoc (eps K X i),eps_sq,mul_one,eps_sq]
  rw [← mul_assoc,e,one_mul]

theorem adj_transpose (m : Mat K X r) : adj K X r mᵀ = (adj K X r m)ᵀ := by
  ext i j
  rw [adj_apply,transpose_apply,transpose_apply,adj_apply,mul_comm (eps K X i)]

theorem adj_mul (m n : Mat K X r) : adj K X r (m * n) = adj K X r n * adj K X r m := by
  ext i j
  rw [adj_apply,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  refine (Equiv.sum_comp (Fin.revPerm (n := size X r))
    (fun k => eps K X i * eps K X j * (m j.rev k * n k i.rev))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro k _
  rw [adj_apply,adj_apply,Fin.revPerm_apply]
  calc
    _ = eps K X i * eps K X j * (m j.rev k.rev * n k.rev i.rev) *
        (eps K X k * eps K X k) := by rw [eps_sq,mul_one]
    _ = _ := by ring

def Skew (m : Mat K X r) : Prop := adj K X r m = -m

theorem skew_transpose (m : Mat K X r) (h : Skew K X m) : Skew K X mᵀ := by
  rw [Skew,adj_transpose,h,transpose_neg]

theorem skew_lie {m n : Mat K X r} (hm : Skew K X m) (hn : Skew K X n) :
    Skew K X ⁅m,n⁆ := by
  rw [Skew,LieRing.of_associative_ring_bracket,map_sub,adj_mul,adj_mul,hm,hn,
      neg_mul_neg,neg_mul_neg,neg_sub]

def sk (m : Mat K X r) : Mat K X r := m - adj K X r m

theorem sk_skew (m : Mat K X r) : Skew K X (sk K X m) := by
  rw [Skew,sk,map_sub,adj_adj,neg_sub]

theorem mirror_rev (i : Point X r) : mirror X r i.val = i.rev.val := by
  simp only [mirror,Fin.val_rev]; omega

theorem adj_unit (i j : Point X r) :
    adj K X r (unit K X r i.val j.val) =
      (eps K X i * eps K X j) • unit K X r j.rev.val i.rev.val := by
  ext a b
  rw [adj_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : b.rev = i ∧ a.rev = j
  · obtain ⟨rfl,rfl⟩ := h
    simp [unit,eps_rev_prod,mul_comm]
  · have hd : ¬(a = j.rev ∧ b = i.rev) := by
      rintro ⟨rfl,rfl⟩
      exact h (by simp)
    simp only [unit,Matrix.of_apply,Fin.val_inj,if_neg h,if_neg hd,mul_zero]

theorem sk_unit (i j : Point X r) :
    sk K X (unit K X r i.val j.val) = unit K X r i.val j.val -
      (eps K X i * eps K X j) • unit K X r (mirror X r j.val) (mirror X r i.val) := by
  rw [sk,adj_unit,mirror_rev,mirror_rev]

theorem adj_unit_nat (i j : ℕ) (hi : i < size X r) (hj : j < size X r) :
    adj K X r (unit K X r i j) =
      (eps K X (r := r) ⟨i,hi⟩ * eps K X (r := r) ⟨j,hj⟩) •
        unit K X r (mirror X r j) (mirror X r i) := by
  simpa only [← mirror_rev] using adj_unit K X (r := r) ⟨i,hi⟩ ⟨j,hj⟩

end Seaweed.Standard.Fold
