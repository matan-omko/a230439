import IndexOne.Transverse
import IndexOne.InnerAction

/-!
# Exchange of positive and negative root coordinates

Reversing the grading element intertwines the diagonal weight operator
with its negative. Each diagonal block of the root action must vanish
because sums of two positive integral weights are nonzero. No choice of
root-vector normalization or ordering is needed.
-/

namespace Seaweed.Transverse
open Module LinearMap LieDeriv
noncomputable section

section Grading
variable {K H ι κ : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]

/-- The only solution of L diag(d) = −n L is zero, even for n = 0. -/
private theorem kills {V : Type*} [AddCommGroup V] [Module K V]
    (d : ι → ℕ) (hd : ∀ i, 0 < d i) (n : ℕ) (L : (ι → K) →ₗ[K] V)
    (hL : ∀ x : ι → K, L (fun i => (d i : K) * x i) + (n : K) • L x = 0)
    (x : ι → K) : L x = 0 := by
  let y := fun i => x i / ((d i : K) + n)
  have he : (fun i => (d i : K) * y i) + (n : K) • y = x := by
    funext i
    have hne : (d i : K) + n ≠ 0 := by
      rw [← Nat.cast_add]
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.add_pos_left (hd i) n))
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← add_mul]
    exact mul_div_cancel₀ _ hne
  rw [← he, map_add, map_smul, hL]

private def grade (d : ι → ℕ) (f : κ → ℕ)
    (z : Double H (ι → K) (κ → K)) : Double H (ι → K) (κ → K) :=
  (0, (fun i => (d i : K) * z.2.1 i), fun j => -(f j : K) * z.2.2 j)

private theorem exchange_of_reversal (dx : ι → ℕ) (dy : κ → ℕ)
    (hx : ∀ i, 0 < dx i) (hy : ∀ j, 0 < dy j)
    (s t : Module.End K H) (T : Module.End K (Double H (ι → K) (κ → K)))
    (hT : Function.Bijective T)
    (hc : ∀ a b : H, T ((a,b),0) = ((s a,t b),0))
    (hg : ∀ z, T (grade dx dy z) = -grade dx dy (T z)) :
    ∃ (A : (ι → K) ≃ₗ[K] (κ → K)) (B : (κ → K) →ₗ[K] (ι → K)),
      T = exchange s t A.toLinearMap B := by
  let X : (ι → K) →ₗ[K] Double H (ι → K) (κ → K) :=
    (inr K _ _).comp (inl K _ _)
  let Y : (κ → K) →ₗ[K] Double H (ι → K) (κ → K) :=
    (inr K _ _).comp (inr K _ _)
  let h := fst K (H × H) ((ι → K) × (κ → K))
  let p := (fst K (ι → K) (κ → K)).comp (snd K (H × H) _)
  let q := (snd K (ι → K) (κ → K)).comp (snd K (H × H) _)
  let TX := T.comp X
  let TY := T.comp Y
  let A := q.comp TX
  let B := p.comp TY
  have ha (x : ι → K) : TX (fun i => (dx i : K) * x i) = -grade dx dy (TX x) := by
    simpa [grade, TX, X] using hg (X x)
  have hb (y : κ → K) : TY (fun j => (dy j : K) * y j) = grade dx dy (TY y) := by
    have hr : grade dx dy (Y y) = -Y (fun j => (dy j : K) * y j) := by
      simp [grade, Y, neg_mul, Pi.neg_def]
      rfl
    have hr' := hg (Y y)
    rw [hr, map_neg, neg_inj] at hr'
    exact hr'
  have hX (x : ι → K) : TX x = (0, 0, A x) := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · apply kills dx hx 0 (h.comp TX) _ x
      intro z
      simp [comp_apply, ha, grade,h]
    · funext i
      apply kills dx hx (dx i) ((LinearMap.proj i).comp (p.comp TX)) _ x
      intro z
      simp [comp_apply, ha, grade, p]
  have hY (y : κ → K) : TY y = (0, B y, 0) := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · apply kills dy hy 0 (h.comp TY) _ y
      intro z
      simp [comp_apply, hb, grade,h]
    · funext j
      apply kills dy hy (dy j) ((LinearMap.proj j).comp (q.comp TY)) _ y
      intro z
      simp [comp_apply, hb, grade, q]
  have he (a b : H) (x : ι → K) (y : κ → K) : T ((a,b),x,y) = ((s a,t b), B y, A x) := by
    have hz : (((a,b),x,y) : Double H (ι → K) (κ → K)) = ((a,b),0) + X x + Y y := by
      simp [X,Y]
    rw [hz,map_add,map_add,hc]
    change ((s a,t b),0) + TX x + TY y = _
    rw [hX,hY]
    simp
  have hA : Function.Bijective A := by
    constructor
    · intro x x' hh
      have hz : T (X x) = T (X x') := (hX x).trans (by rw [hh, ← hX x']; rfl)
      exact congrArg (fun z => z.2.1) (hT.1 hz)
    · intro y
      obtain ⟨⟨⟨a,b⟩,x,z⟩,hw⟩ := hT.2 (0,0,y)
      rw [he] at hw
      exact ⟨x,congrArg (fun v => v.2.2) hw⟩
  refine ⟨LinearEquiv.ofBijective A hA, B, ?_⟩
  apply LinearMap.ext
  rintro ⟨⟨a,b⟩,x,y⟩
  exact he a b x y


end Grading

section Lie
variable {K H D ι κ : Type*} [RCLike K] [AddCommGroup H] [Module K H]
    [NormedLieRing D] [NormedLieSpace K D] [FiniteDimensional K D]

theorem prod_expEnd_bijective (K : Type*) [RCLike K] {D : Type*}
    [NormedLieRing D] [NormedLieSpace K D] [FiniteDimensional K D] (xs : List D) :
    Function.Bijective (xs.map fun x => expEnd (adj K D x)).prod := by
  induction xs with
  | nil => exact Function.bijective_id
  | cons x xs ih =>
    have hi : Function.Bijective (expEnd (adj K D x)) := by
      apply Function.bijective_iff_has_inverse.mpr
      refine ⟨expEnd (-(adj K D x)), ?_, ?_⟩
      · intro y
        rw [← End.mul_apply, expEnd_neg_mul, End.one_apply]
      · intro y
        rw [← End.mul_apply, expEnd_mul_neg, End.one_apply]
    exact hi.comp ih

/-- The signed Cartan grading and its reversal force the two root spaces
to be exchanged. Both maps are obtained from the given product. -/
theorem prod_exchange
    (e : D ≃ₗ[K] Double H (ι → K) (κ → K)) (h : D) (dx : ι → ℕ) (dy : κ → ℕ)
    (hx : ∀ i, 0 < dx i) (hy : ∀ j, 0 < dy j)
    (hdiag : ∀ x : D, e ⁅h,x⁆ = (0, (fun i => (dx i : K) * (e x).2.1 i),
      fun j => -(dy j : K) * (e x).2.2 j))
    (s t : Module.End K H) (xs : List D)
    (hneg : (xs.map fun x => expEnd (adj K D x)).prod h = -h)
    (hcart : ∀ a b : H, e ((xs.map fun x => expEnd (adj K D x)).prod
      (e.symm ((a,b),0))) = ((s a,t b),0)) :
    ∃ (A : (ι → K) ≃ₗ[K] (κ → K)) (B : (κ → K) →ₗ[K] (ι → K)),
      (xs.map fun x => expEnd (adj K D x)).prod =
        e.symm.conj (exchange s t A.toLinearMap B) := by
  let W := (xs.map fun x => expEnd (adj K D x)).prod
  have hT : Function.Bijective (e.conj W) :=
    e.bijective.comp ((prod_expEnd_bijective K xs).comp e.symm.bijective)
  have hg : ∀ v, e.conj W (grade dx dy v) = -grade dx dy (e.conj W v) := by
    intro v
    have hd (x : D) : e ⁅h,x⁆ = grade dx dy (e x) := hdiag x
    have hr := hd (e.symm v)
    rw [e.apply_symm_apply] at hr
    rw [LinearEquiv.conj_apply_apply, ← hr, e.symm_apply_apply,
      LinearEquiv.conj_apply_apply, ← hd]
    have hw : W ⁅h,e.symm v⁆ = ⁅W h,W (e.symm v)⁆ := prod_expEnd_adj_lie K xs _ _
    have hn : W h = -h := hneg
    rw [hw, hn, neg_lie, map_neg]
  obtain ⟨A, B, hAB⟩ := exchange_of_reversal dx dy hx hy s t (e.conj W) hT hcart hg
  refine ⟨A,B,?_⟩
  rw [← hAB]
  apply LinearMap.ext
  intro z
  simp [LinearEquiv.conj_apply_apply, W]


end Lie

section Reflection
open Weyl
variable {K H : Type} [RCLike K] [AddCommGroup H] [Module K H]
    {D ι κ : Type*} [NormedLieRing D] [NormedLieSpace K D] [FiniteDimensional K D]

private theorem refl_neg (P : H ≃ₗ[K] Dual K H) {U : Submodule K H}
    (hU : IsCompl U (orth P U)) {a : H} (ha : a ∈ U) : reflection P hU a = -a := by
  have hp := proj_sum P hU ha ((orth P U).zero_mem)
  rw [add_zero] at hp
  rw [reflection, LinearMap.sub_apply, LinearMap.smul_apply, hp, id_apply, two_smul]
  abel

/-- A grading element whose Cartan coordinates lie in the respective
cascade spans is automatically reversed by the two reflections. -/
theorem prod_exchange_of_mem
    (e : D ≃ₗ[K] Double H (ι → K) (κ → K)) (h : D) (dx : ι → ℕ) (dy : κ → ℕ)
    (hx : ∀ i, 0 < dx i) (hy : ∀ j, 0 < dy j)
    (hdiag : ∀ x : D, e ⁅h,x⁆ = (0, (fun i => (dx i : K) * (e x).2.1 i),
      fun j => -(dy j : K) * (e x).2.2 j))
    (P : H ≃ₗ[K] Dual K H) {U V : Submodule K H}
    (hU : IsCompl U (orth P U)) (hV : IsCompl V (orth P V))
    (xs : List D)
    (hcart : ∀ a b : H, e ((xs.map fun x => expEnd (adj K D x)).prod
      (e.symm ((a,b),0))) = ((reflection P hU a,reflection P hV b),0))
    (hfst : (e h).1.1 ∈ U) (hsnd : (e h).1.2 ∈ V) :
    ∃ (A : (ι → K) ≃ₗ[K] (κ → K)) (B : (κ → K) →ₗ[K] (ι → K)),
      (xs.map fun x => expEnd (adj K D x)).prod =
        e.symm.conj (exchange (reflection P hU) (reflection P hV) A.toLinearMap B) := by
  refine prod_exchange e h dx dy hx hy hdiag _ _ xs ?_ hcart
  have hz := hdiag h
  rw [lie_self, map_zero] at hz
  have hh : (((e h).1.1,(e h).1.2), (0 : (ι → K) × (κ → K))) = e h := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i
      have hl : (dx i : K) * (e h).2.1 i = 0 := congrArg (fun z => z.2.1 i) hz.symm
      exact ((mul_eq_zero.mp hl).resolve_left (Nat.cast_ne_zero.mpr (hx i).ne')).symm
    · funext j
      have hl : -(dy j : K) * (e h).2.2 j = 0 := congrArg (fun z => z.2.2 j) hz.symm
      exact ((mul_eq_zero.mp hl).resolve_left
        (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (hy j).ne'))).symm
  have hw := hcart (e h).1.1 (e h).1.2
  rw [hh, e.symm_apply_apply, refl_neg P hU hfst, refl_neg P hV hsnd] at hw
  apply e.injective
  rw [hw, map_neg]
  simpa using congrArg Neg.neg hh

end Reflection
end
end Seaweed.Transverse
