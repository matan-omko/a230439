import IndexOne.StandardCenterWeights

/-!
# Simple weights give coordinates on the Cartan

The first r diagonal entries recover the expansion coefficients.
Vanishing of all simple weights makes these coefficients equal.
The final matrix entry in A and the mirrored entries in B, C and D
then force their common value to vanish in characteristic zero.
-/

noncomputable section
namespace Seaweed.Standard
open Family Module

variable {K : Type} [Field K] {X : Family} {r : ℕ}

private theorem cartan_coeff (c : Fin r → K) (j : Fin r) :
    diagCoord K X r j (∑ i, c i • diagonal K X r i) = c j := by
  change diagCoord K X r (pivot X r j).val _ = _
  rw [diagCoord_val]
  simp [Matrix.sum_apply, Matrix.smul_apply, diagonal_pivot]

private theorem last_coord_A (c : Fin r → K) :
    diagCoord K .A r r (∑ i, c i • diagonal K .A r i) = -∑ i, c i := by
  have hn : r < size .A r := by simp [size]
  have h (j : Fin r) : r ≠ j.val := Nat.ne_of_gt j.isLt
  rw [diagCoord, dif_pos hn]
  change (∑ i, c i • diagonal K .A r i) ⟨r,hn⟩ ⟨r,hn⟩ = _
  simp [Matrix.sum_apply, Matrix.smul_apply, diagonal, unit, h]

private theorem const_coord {M : Mat K X r} (hz : ∀ i, weight K X r i M = 0) (j : ℕ)
    (hj : j < r) : diagCoord K X r j M = diagCoord K X r 0 M := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have he := hz ⟨j,by omega⟩
    have hne : j + 1 ≠ r := by omega
    simp only [weight, hne, and_false, if_false, LinearMap.sub_apply, sub_eq_zero] at he
    exact he.symm.trans (ih (by omega))

variable [CharZero K]

private theorem eq_neg_zero {a : K} (ha : a = -a) : a = 0 := by
  have h : (2:K) * a = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp ha
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

theorem cartan_zero_of_weights (hr : X.startsAt ≤ r) {M : Mat K X r}
    (hM : M ∈ cartanSpan K X r) (hz : ∀ i, weight K X r i M = 0) : M = 0 := by
  have cst := const_coord hz
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hM
  have hcst (j : Fin r) : c j = diagCoord K X r 0 M := by
    rw [← cst j j.isLt, ← hc, cartan_coeff]
  have hzero (j : Fin r) : c j = 0 := by
    rw [hcst j]
    have hk : r-1 < r := by have := j.isLt; omega
    have he := hz ⟨r-1,hk⟩
    have hr' : r-1+1 = r := by omega
    cases X with
    | A =>
      simp only [weight, reduceCtorEq, false_and, if_false, LinearMap.sub_apply,
        sub_eq_zero, cst _ hk, hr'] at he
      have ht : diagCoord K .A r r M = -∑ i, c i := by rw [← hc, last_coord_A]
      simp only [ht, hcst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at he
      have h : ((r:K) + 1) * diagCoord K .A r 0 M = 0 := by
        rw [add_mul, one_mul, add_comm]
        exact eq_neg_iff_add_eq_zero.mp he
      exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero r)
    | B =>
      simp only [weight, reduceCtorEq, false_and, if_false, LinearMap.sub_apply,
        sub_eq_zero, cst _ hk, hr'] at he
      have hm := cartan_mirror hM (by decide) (n := r) (by simp [size]; omega)
      rw [show mirror .B r r = r by simp [mirror,size]; omega] at hm
      exact he.trans (eq_neg_zero hm)
    | C =>
      simp only [weight, hr', and_self, if_true, LinearMap.sub_apply, sub_eq_zero,
        cartan_mirror hM (by decide) (n := r-1) (by simp [size]; omega), cst _ hk] at he
      exact eq_neg_zero he
    | D =>
      change 2 ≤ r at hr
      have hk' : r - 2 < r := by omega
      simp only [weight, hr', reduceCtorEq, false_and, and_self, if_false, if_true,
        LinearMap.sub_apply, sub_eq_zero,
        cartan_mirror hM (by decide) (n := r-1) (by simp [size]; omega),
        cst _ hk, cst _ hk'] at he
      exact eq_neg_zero he
  rw [← hc]
  simp [hzero]

theorem cartan_coordinates (K : Type) [Field K] [CharZero K] (X : Family) (r : ℕ)
    (hr : X.startsAt ≤ r) :
    ∃ h : (Fin r → K) →ₗ[K] Mat K X r, Function.Injective h ∧
      LinearMap.range h = cartanSpan K X r ∧ ∀ u i, weight K X r i (h u) = u i := by
  let C := cartanSpan K X r
  let w : C →ₗ[K] (Fin r → K) := (LinearMap.pi (weight K X r)).comp C.subtype
  have hi : Function.Injective w := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro M hm
    exact Subtype.ext (cartan_zero_of_weights hr M.property (fun i => congrFun hm i))
  have he : finrank K C = finrank K (Fin r → K) := by
    rw [finrank_pi, Fintype.card_fin]
    exact diagonal_dim K X r
  let e := LinearEquiv.ofBijective w
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩
  refine ⟨C.subtype.comp e.symm.toLinearMap, C.subtype_injective.comp e.symm.injective, ?_, ?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.symm.surjective),
      Submodule.range_subtype]
  · exact fun u i => congrFun (e.apply_symm_apply u) i

end Seaweed.Standard
