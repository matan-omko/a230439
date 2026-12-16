import IndexOne.TypeB
import IndexOne.TypeD

/-!
# The four classical rank sequences

Rank r means r+1 vertices in type A. The other three counts are the finite
models of the corresponding files. The statements here use all natural ranks
with the model conventions at low ranks.
-/
noncomputable section
namespace Seaweed

open Filter Finset
open scoped Topology

namespace TypeA

def ordered (r : ℕ) := indexOnePairs (r+1)

theorem renewal (r : ℕ) :
    ordered r = G r + 2 * ∑ i ∈ range (r+1), E i * V (r-i) := by
  rw [ordered, indexOnePairs_succ, F_rec]

def model : Boundary :=
  ⟨ordered, G, E, renewal, G_summable, E_summable, 1,
   pos_one.trans_le (show M 1 ≤ E 1 from count_mono
     (fun _ hw => ⟨hw.1, hw.2.1, hw.2.2.1⟩) 1)⟩

/-- Convert the rank constant to the vertex constant of Seaweed.main_result. -/
theorem prefactor_eq (ρ : ℝ) : prefactor ρ = ρ * model.constant ρ := by
  unfold prefactor Boundary.constant
  simp only [model, sq, mul_assoc]

end TypeA

/-- This identity includes rank zero. A crossing requires at least two sites. -/
theorem TypeD.crossing_count (r : ℕ) :
    Nat.card (TypeD.Crossing r) =
      if 2 ∣ r ∧ 0 < r then 2 * indexOnePairs (r/2) else 0 := by
  unfold TypeD.Crossing
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  split
  · rename_i h
    have e : r/2 = r/2-1+1 := by omega
    have he : (fun w : Word => Path w ∧ 2 * (w.length + 1) = r) =
        (fun w => Path w ∧ w.length = r/2-1) := by
      funext w
      apply propext
      constructor <;> rintro ⟨hw,hw'⟩ <;> exact ⟨hw,by omega⟩
    rw [he]
    congr 1
    conv => rhs; rw [e, indexOnePairs_succ]
    unfold F count AtLength
    simp only [and_left_comm, and_self, and_assoc, and_comm]
    simp only [← and_assoc, and_self]
  · rename_i h
    have he : (fun w : Word => Path w ∧ 2 * (w.length + 1) = r) =
        (fun _ => False) := by
      funext w
      apply propext
      simp only [iff_false]
      rintro ⟨_,hw⟩
      omega
    rw [he]
    simp [AtLength]

inductive Family where
  | A | B | C | D
  deriving DecidableEq

namespace Family

def model : Family → Boundary
  | A => TypeA.model
  | B => TypeB.model
  | C => TypeC.model
  | D => TypeD.model

@[simp] theorem A_count (r : ℕ) : A.model.ordered r = indexOnePairs (r+1) := rfl
@[simp] theorem B_count (r : ℕ) : B.model.ordered r = TypeB.ordered r := rfl
@[simp] theorem C_count (r : ℕ) : C.model.ordered r = TypeC.ordered r := rfl
@[simp] theorem D_count (r : ℕ) : D.model.ordered r = TypeD.ordered r := rfl

theorem BC (r : ℕ) : B.model.ordered r = C.model.ordered r := TypeB.equal_C r

private theorem maximal (f : Family → ℝ) : ∃ x, ∀ y, f y ≤ f x := by
  let s : Finset Family := {A,B,C,D}
  have h (x : Family) : x ∈ s := by cases x <;> simp [s]
  obtain ⟨x,_,hx⟩ := s.exists_max_image f ⟨A,h A⟩
  exact ⟨x,fun y => hx y (h y)⟩

/-- The common disk contains only the simple pole after the analytic part is removed. -/
def PoleOn (X : Family) (ρ R : ℝ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h {z | ‖z‖ < R} ∧
    (∀ z : ℂ, ‖z‖ < ρ →
      HasSum (fun n : ℕ => (X.model.ordered n : ℂ) * z^n)
        (h z + (X.model.constant ρ : ℂ) / (1 - z / ρ))) ∧
    (∃ hm : MeromorphicAt (fun z => h z + (X.model.constant ρ : ℂ) / (1 - z / ρ)) (ρ : ℂ),
      hm.order = ((-1 : ℤ) : WithTop ℤ))

theorem common_disk {ρ : ℝ} (hs : IsRoot ρ) :
    ∃ R : ℝ, ρ < R ∧ ∀ X : Family, X.PoleOn ρ R := by
  have ha (X : Family) : ∃ R : ℝ, ρ < R ∧ X.PoleOn ρ R := X.model.dominant_pole hs
  choose R hr hp using ha
  obtain ⟨u,hu⟩ := maximal (fun X => -R X)
  refine ⟨R u,hr u,fun X => ?_⟩
  obtain ⟨h,h₁,h₂,h₃⟩ := hp X
  exact ⟨h,fun z hz => h₁ z (lt_of_lt_of_le hz (neg_le_neg_iff.mp (hu X))),h₂,h₃⟩

open Boundary in
/-- A canonical statement for all four rank models, including a common error
bound and a common analytic disk. -/
theorem unified :
    ∃ ρ : ℝ, IsRoot ρ ∧ (∀ x, IsRoot x → x = ρ) ∧ 87/50 < ρ⁻¹ ∧
    ∃ θ B₀ R : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ B₀ ∧ ρ < R ∧ ∀ X : Family,
      (series X.model.ordered = series X.model.H +
        2 * series X.model.L * series E * (1 - series M)⁻¹) ∧
      X.PoleOn ρ R ∧
      0 < X.model.constant ρ ∧
      (∀ r : ℕ, |(X.model.ordered r : ℝ) * ρ^r - X.model.constant ρ| ≤ B₀ * θ^r) ∧
      Tendsto (fun r : ℕ => (X.model.ordered r : ℝ)^((r : ℝ)⁻¹)) atTop (𝓝 ρ⁻¹) ∧
      Tendsto (fun r : ℕ => (X.model.ordered (r+1) : ℝ) / X.model.ordered r) atTop (𝓝 ρ⁻¹) ∧
      (∀ Y : Family, Tendsto (fun r : ℕ => (X.model.ordered r : ℝ) / Y.model.ordered r)
         atTop (𝓝 (X.model.mass ρ / Y.model.mass ρ))) := by
  obtain ⟨ρ,hs,hu⟩ := unique_positive_root
  choose θ b ht ht' hb he using fun X : Family => (X.model.estimate hs).2
  obtain ⟨u,tu⟩ := maximal θ
  obtain ⟨v,bv⟩ := maximal b
  obtain ⟨R,hr,hp⟩ := common_disk hs
  refine ⟨ρ,hs,hu,growth_lower hs,θ u,b v,R,ht u,ht' u,hb v,hr,fun X =>
    ⟨X.model.generating_function,hp X,(X.model.estimate hs).1,?_,(X.model.growth_limits hs).1,
      (X.model.growth_limits hs).2,fun Y => X.model.relative_limit Y.model hs⟩⟩
  intro r
  exact (he X r).trans (mul_le_mul (bv X) (pow_le_pow_left₀ (ht X).le (tu X) r)
    (pow_nonneg (ht X).le _) (hb v))

end Family
end Seaweed
