import IndexOne.StandardOneCoordinates

/-!
# Exact stabilizers at rank one

For a two-dimensional row algebra an off-diagonal entry is a Frobenius
functional. In the three-dimensional case its stabilizer has dimension
at most one. A vector built from the three values of an arbitrary
functional proves that dimension zero is impossible.
-/
namespace Seaweed.Standard.One
open Family Module
noncomputable section
variable {K : Type} [Field K] [CharZero K] {X : Family} {p : Pair 1}

theorem upper_zero (hr : X.startsAt ≤ 1) (he : p.1 0 = false) (hf : p.2 0 = true) :
    Kirillov.index K (algebra K X 1 p) = 0 := by
  apply (Kirillov.index_zero_iff ..).mpr
  refine ⟨upper K X p,?_⟩
  intro x hx
  obtain ⟨a,b,c,h,_,hc⟩ := coordinates hr x
  obtain ⟨rfl,rfl⟩ := vanish_upper hr he (Kirillov.mem_stabilizer.mpr hx) h
  apply Subtype.ext
  rw [h,hc hf]
  change triple X (0 : K) 0 0 = 0
  simp [triple]

theorem lower_zero (hr : X.startsAt ≤ 1) (he : p.1 0 = true) (hf : p.2 0 = false) :
    Kirillov.index K (algebra K X 1 p) = 0 := by
  apply (Kirillov.index_zero_iff ..).mpr
  refine ⟨lower K X p,?_⟩
  intro x hx
  obtain ⟨a,b,c,h,hb,_⟩ := coordinates hr x
  obtain ⟨rfl,rfl⟩ := vanish_lower hr hf (Kirillov.mem_stabilizer.mpr hx) h
  apply Subtype.ext
  rw [h,hb he]
  change triple X (0 : K) 0 0 = 0
  simp [triple]

theorem upper_le (hr : X.startsAt ≤ 1) (he : p.1 0 = false) :
    Kirillov.index K (algebra K X 1 p) ≤ 1 := by
  refine (Kirillov.index_le (upper K X p)).trans ?_
  let f := (lower K X p).comp (Kirillov.stabilizer (upper K X p)).subtype
  have hi : Function.Injective f := by
    apply injective_iff_map_eq_zero f |>.mpr
    intro x hx
    obtain ⟨a,b,c,h,_,_⟩ := coordinates hr x.val
    obtain ⟨rfl,rfl⟩ := vanish_upper hr he x.property h
    change x.val.val (hi X) (lo X) = 0 at hx
    rw [h,(entries X hr _ _ _).2.2] at hx
    apply Subtype.ext
    apply Subtype.ext
    change x.val.val = 0
    rw [h,hx]
    simp [triple]
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem full_nonzero (hr : X.startsAt ≤ 1) (he : p.1 0 = false) (hf : p.2 0 = false) :
    Kirillov.index K (algebra K X 1 p) ≠ 0 := by
  intro h0
  obtain ⟨φ,hφ⟩ := (Kirillov.index_zero_iff ..).mp h0
  let v (a b c : K) := a • hVec K X p + b • eVec K X he + c • fVec K X hf
  have val (a b c : K) : (v a b c).val = triple X a b c := rfl
  have test (a b c : K)
      (h : ∀ d e f : K,
        (b*f-c*e)*φ (hVec K X p) + (scale K X*(a*e-b*d))*φ (eVec K X he)
          + (scale K X*(c*d-a*f))*φ (fVec K X hf) = 0) :
      a = 0 ∧ b = 0 ∧ c = 0 := by
    have hz : v a b c = 0 := by
      apply hφ
      intro y
      obtain ⟨d,e,f,hy,_,_⟩ := coordinates hr y
      have hl : ⁅v a b c,y⁆ =
          v (b*f-c*e) (scale K X*(a*e-b*d)) (scale K X*(c*d-a*f)) := by
        apply Subtype.ext
        rw [LieSubalgebra.coe_bracket,val,hy,bracket X hr,val]
      rw [Kirillov.form_apply,hl]
      simpa only [v,map_add,map_smul,smul_eq_mul] using h d e f
    have hv : triple X a b c = 0 := congrArg Subtype.val hz
    have hh := entries X hr a b c
    rw [hv] at hh
    simpa [eq_comm] using hh
  have hz := test (φ (hVec K X p)) (scale K X * φ (fVec K X hf))
    (scale K X * φ (eVec K X he)) (by intros; ring)
  have hH := hz.1
  have hF := (mul_eq_zero.mp hz.2.1).resolve_left scale_ne
  have hE := (mul_eq_zero.mp hz.2.2).resolve_left scale_ne
  exact one_ne_zero (test 1 0 0 (by simp [hH,hE,hF])).1

theorem full_one (hr : X.startsAt ≤ 1) (he : p.1 0 = false) (hf : p.2 0 = false) :
    Kirillov.index K (algebra K X 1 p) = 1 := by
  have hn := full_nonzero (K := K) hr he hf
  have hu := upper_le (K := K) hr he
  omega

end
end Seaweed.Standard.One
