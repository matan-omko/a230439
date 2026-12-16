import IndexOne.BCDSkew

/-!
# The split classical forms

In the reflected order the defining form is supported on the
anti-diagonal. Its transpose is its inverse. The form is symmetric
for B and D, alternating for C.
-/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix
variable (K : Type) [Field K] (X : Family) {r : ℕ}

def formM (r : ℕ) : Mat K X r :=
  Matrix.of fun i j => if i.rev = j then eps K X (r := r) i else 0

theorem form_transpose (r : ℕ) :
    (formM K X r)ᵀ = if X = .C then -formM K X r else formM K X r := by
  ext i j
  by_cases h : i.rev = j
  · subst j
    rw [Matrix.transpose_apply]
    by_cases hc : X = .C
    · rw [if_pos hc,Matrix.neg_apply]
      simp only [formM,Matrix.of_apply,Fin.rev_rev,ite_true,eps_rev,if_pos hc]
    rw [if_neg hc]
    simp only [formM,Matrix.of_apply,Fin.rev_rev,ite_true,eps_rev,if_neg hc]
  · have h' : j.rev ≠ i := fun e => h (by rw [← e,Fin.rev_rev])
    split <;> simp [formM,h,h']

theorem form_mul (m : Mat K X r) (i j : Point X r) :
    (formM K X r * m) i j = eps K X i * m i.rev j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i.rev (Finset.mem_univ _)]
  · simp [formM]
  · intro k _ hk
    simp [formM,hk.symm]

theorem mul_form (m : Mat K X r) (i j : Point X r) :
    (m * formM K X r) i j = m i j.rev * eps K X j.rev := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem j.rev (Finset.mem_univ _)]
  · simp only [formM,Matrix.of_apply,Fin.rev_rev,ite_true]
  · intro k _ hk
    have hn : k.rev ≠ j := fun e => hk (by rw [← e,Fin.rev_rev])
    simp [formM,hn]

theorem form_right_inverse (r : ℕ) : formM K X r * (formM K X r)ᵀ = 1 := by
  ext i j
  rw [form_mul,Matrix.transpose_apply]
  by_cases h : i = j
  · subst j
    simp [formM,eps_sq]
  · simp [Matrix.one_apply,formM,h,Ne.symm h]

theorem form_left_inverse (r : ℕ) : (formM K X r)ᵀ * formM K X r = 1 := by
  have h := form_right_inverse K X r
  rw [form_transpose] at h ⊢
  split <;> simp_all

theorem form_adjoint (m : Mat K X r) :
    mᵀ * formM K X r = formM K X r * adj K X r m := by
  ext i j
  rw [mul_form,Matrix.transpose_apply,form_mul,adj_apply,Fin.rev_rev]
  have he : eps K X i.rev * eps K X j = eps K X i * eps K X j.rev := by
    rw [eps_rev,eps_rev]
    split <;> simp
  rw [he,← mul_assoc,← mul_assoc,eps_sq,one_mul,mul_comm]

theorem skew_iff_form (m : Mat K X r) :
    Skew K X m ↔ mᵀ * formM K X r + formM K X r * m = 0 := by
  rw [form_adjoint,← Matrix.mul_add,Skew,← add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    rw [h,Matrix.mul_zero]
  · intro h
    have e := congrArg ((formM K X r)ᵀ * ·) h
    dsimp only at e
    rwa [← Matrix.mul_assoc,form_left_inverse,Matrix.one_mul,Matrix.mul_zero] at e

theorem ambient_iff_form [CharZero K] (hx : X ≠ .A) (m : Mat K X r) :
    m ∈ ambient K X r ↔ mᵀ * formM K X r + formM K X r * m = 0 :=
  (ambient_iff K X hx m).trans (skew_iff_form K X m)

end Seaweed.Standard.Fold
