import IndexOne.StandardOneMatrix

/-!
# A three-coordinate description from Lie generation at rank one
-/
namespace Seaweed.Standard.One
open Family Matrix
noncomputable section

variable {K : Type} [Field K] {X : Family} {p : Pair 1}

theorem coordinates (hr : X.startsAt ≤ 1) (x : algebra K X 1 p) :
    ∃ a b c : K, x.val = triple X a b c ∧ (p.1 0 = true → b = 0) ∧
      (p.2 0 = true → c = 0) := by
  obtain ⟨x,hx⟩ := x
  change ∃ a b c : K, x = triple X a b c ∧ _ ∧ _
  unfold algebra at hx
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    rcases hx with ((⟨i,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩)
    · exact ⟨1,0,0,by rw [Fin.eq_zero i]; simp [triple],fun _ => rfl,fun _ => rfl⟩
    · change p.1 i = false at hi
      rw [Fin.eq_zero i] at hi ⊢
      exact ⟨0,1,0,by simp [triple],by simp [hi],fun _ => rfl⟩
    · change p.2 i = false at hi
      rw [Fin.eq_zero i] at hi ⊢
      exact ⟨0,0,1,by simp [triple],fun _ => rfl,by simp [hi]⟩
  | zero => exact ⟨0,0,0,by simp [triple],fun _ => rfl,fun _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,c,rfl,hb,hc⟩ := hx
    obtain ⟨d,e,f,rfl,he,hf⟩ := hy
    refine ⟨a+d,b+e,c+f,?_,fun h => by simp [hb h,he h],fun h => by simp [hc h,hf h]⟩
    simp only [triple,add_smul]
    ac_rfl
  | smul u x _ hx =>
    obtain ⟨a,b,c,rfl,hb,hc⟩ := hx
    exact ⟨u*a,u*b,u*c,by simp [triple,smul_add,smul_smul],
      fun h => by simp [hb h],fun h => by simp [hc h]⟩
  | lie x y _ _ hx hy =>
    obtain ⟨a,b,c,rfl,hb,hc⟩ := hx
    obtain ⟨d,e,f,rfl,he,hf⟩ := hy
    exact ⟨_,_,_,bracket X hr _ _ _ _ _ _,fun h => by simp [hb h,he h],
      fun h => by simp [hc h,hf h]⟩

def hVec (K : Type) [Field K] (X : Family) (p : Pair 1) : algebra K X 1 p :=
  ⟨diagonal K X 1 0,diagonal_mem K X 1 p 0⟩

def eVec (K : Type) [Field K] (X : Family) (he : p.1 0 = false) : algebra K X 1 p :=
  ⟨positive K X 1 0,positive_mem K X 1 p 0 he⟩

def fVec (K : Type) [Field K] (X : Family) (hf : p.2 0 = false) : algebra K X 1 p :=
  ⟨(positive K X 1 0)ᵀ,negative_mem K X 1 p 0 hf⟩

theorem h_val : (hVec K X p).val = triple X 1 0 0 := by simp [hVec,triple]

theorem e_val (he : p.1 0 = false) : (eVec K X he).val = triple X 0 1 0 := by
  simp [eVec,triple]

theorem f_val (hf : p.2 0 = false) : (fVec K X hf).val = triple X 0 0 1 := by
  simp [fVec,triple]

def upper (K : Type) [Field K] (X : Family) (p : Pair 1) : Module.Dual K (algebra K X 1 p) :=
  (Matrix.entryLinearMap K K (lo X) (hi X)).comp (algebra K X 1 p).toSubmodule.subtype

def lower (K : Type) [Field K] (X : Family) (p : Pair 1) : Module.Dual K (algebra K X 1 p) :=
  (Matrix.entryLinearMap K K (hi X) (lo X)).comp (algebra K X 1 p).toSubmodule.subtype

theorem scale_ne [CharZero K] : scale K X ≠ 0 := by
  unfold scale
  split <;> simp

theorem vanish_upper [CharZero K] (hr : X.startsAt ≤ 1) (he : p.1 0 = false)
    {x : algebra K X 1 p} (hx : x ∈ Kirillov.stabilizer (upper K X p)) {a b c : K}
    (heq : x.val = triple X a b c) : a = 0 ∧ b = 0 := by
  have h₁ := Kirillov.mem_stabilizer.mp hx (hVec K X p)
  have h₂ := Kirillov.mem_stabilizer.mp hx (eVec K X he)
  change ⁅x.val,(hVec K X p).val⁆ (lo X) (hi X) = 0 at h₁
  change ⁅x.val,(eVec K X he).val⁆ (lo X) (hi X) = 0 at h₂
  rw [heq,h_val,bracket X hr,(entries X hr _ _ _).2.1] at h₁
  rw [heq,e_val,bracket X hr,(entries X hr _ _ _).2.1] at h₂
  simp [scale_ne] at h₁ h₂
  exact ⟨h₂,h₁⟩

theorem vanish_lower [CharZero K] (hr : X.startsAt ≤ 1) (hf : p.2 0 = false)
    {x : algebra K X 1 p} (hx : x ∈ Kirillov.stabilizer (lower K X p)) {a b c : K}
    (heq : x.val = triple X a b c) : a = 0 ∧ c = 0 := by
  have h₁ := Kirillov.mem_stabilizer.mp hx (hVec K X p)
  have h₂ := Kirillov.mem_stabilizer.mp hx (fVec K X hf)
  change ⁅x.val,(hVec K X p).val⁆ (hi X) (lo X) = 0 at h₁
  change ⁅x.val,(fVec K X hf).val⁆ (hi X) (lo X) = 0 at h₂
  rw [heq,h_val,bracket X hr,(entries X hr _ _ _).2.2] at h₁
  rw [heq,f_val,bracket X hr,(entries X hr _ _ _).2.2] at h₂
  simp [scale_ne] at h₁ h₂
  exact ⟨h₂,h₁⟩

end
end Seaweed.Standard.One
