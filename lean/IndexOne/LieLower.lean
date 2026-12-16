import IndexOne.OnePoint
import IndexOne.InnerAction
import IndexOne.LieMinors
import IndexOne.MinorLimitExp
import IndexOne.LieTransport
import IndexOne.Transverse

/-!
# A lower bound on the actual coadjoint index from one relative position

Let q be the image of a Lagrangian Lie embedding and g a product of
inner exponentials. Choose a linear space a with q + gq + a = D.
It suffices that a preserve a δ-dimensional subspace U of q ∩ gq.
Then the index of q is at least δ. Neither rank bounds on Kirillov
forms nor assumptions on exceptional functionals occur as inputs.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1800000
namespace Seaweed
open Module LinearMap LieDeriv

namespace OnePoint
variable {K D : Type*} [RCLike K] [NormedLieRing D] [NormedLieSpace K D]
  [FiniteDimensional K D]

/-- Ordered product of adjoint exponentials. -/
def innerWord (K : Type*) [RCLike K] {D : Type*} [NormedLieRing D]
    [NormedLieSpace K D] [FiniteDimensional K D] (xs : List D) : End K D :=
  (xs.map fun x => expEnd (adj K D x)).prod

theorem inner_cons (x : D) (xs : List D) :
    innerWord K (x :: xs) = expEnd (adj K D x) * innerWord K xs := rfl

omit [FiniteDimensional K D] in
theorem minors_le {q U : Submodule K D} (k : ℕ) (hu : U ≤ q) :
    minors q q k ≤ minors q U k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,ℓ,hi,hv,rfl⟩
  exact minor_mem q U u ℓ hi (fun i y hy => hv i y (hu hy))

/-- Iterated left derivatives at a specified endomorphism. -/
def Jets (g : End K D) (p : poly K D) : Prop :=
  ∀ w : List D, ev g (((w.map (Llin (adj K D))).prod) p) = 0

theorem Jets.step {g : End K D} {p : poly K D} (h : Jets g p) (x : D) (t : K) :
    Jets (expEnd (t • adj K D x) * g) p := by
  intro w
  apply exp_step (adj K D) x t g
  intro n
  have ht := h (List.replicate n x ++ w)
  rw [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate] at ht
  exact ht

theorem Jets.identity {xs : List D} {p : poly K D} (h : Jets (innerWord K xs) p) :
    Jets 1 p := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    have ht := h.step x (-1)
    rw [neg_one_smul,inner_cons,← mul_assoc,expEnd_neg_mul,one_mul] at ht
    exact ht

theorem Jets.exp {xs : List D} {p : poly K D} (h : Jets (innerWord K xs) p) (x : D) :
    ev (expEnd (adj K D x)) p = 0 := by
  have ht := h.identity.step x 1
  rw [one_smul,mul_one] at ht
  exact ht []

variable {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  (i : L →ₗ⁅K⁆ D)

omit [FiniteDimensional K D] [FiniteDimensional K L] in
theorem closed {x y : D} (hx : x ∈ range i.toLinearMap) (hy : y ∈ range i.toLinearMap) :
    ⁅x,y⁆ ∈ range i.toLinearMap := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨⁅u,v⁆, i.map_lie u v⟩

theorem jets_of_transverse (a U : Submodule K D) (xs : List D) (δ : ℕ)
    (ht : range i.toLinearMap ⊔ (range i.toLinearMap).map (innerWord K xs) ⊔ a = ⊤)
    (hU : U ≤ range i.toLinearMap)
    (hV : U ≤ (range i.toLinearMap).map (innerWord K xs))
    (ha : ∀ x ∈ a, ∀ y ∈ U, ⁅x,y⁆ ∈ U) (hd : δ ≤ finrank K U)
    (p : poly K D)
    (hp : p ∈ minors (range i.toLinearMap) (range i.toLinearMap) (finrank K L - δ + 1)) :
    Jets (innerWord K xs) p := by
  let k := finrank K L - δ + 1
  let q := range i.toLinearMap
  let d : Frame K D (poly K D) :=
    { q := q
      a := a
      P := minors q q k
      S := minors q U k
      L := Llin (adj K D)
      R := Rlin (adj K D)
      ev := (ev (innerWord K xs)).toLinearMap
      g := innerWord K xs
      bracket := fun x y => ⁅x,y⁆
      commLL := commLL_adj K
      commRL := commRL (adj K D)
      left := fun x hx => L_mem _ _ _ _ x (fun _ hy => closed i hx hy)
      right := fun x hx => R_mem _ _ _ _ x (fun _ hy => closed i hx hy)
      contain := minors_le k hU
      preserve := fun x hx => L_mem _ _ _ _ x (ha x hx)
      vanish := vanish_of_le_range i.toLinearMap U (innerWord K xs) δ hV hd
      swap := LieDeriv.swap (adj K D) (innerWord K xs) (prod_expEnd_adj_intertwine K xs)
      transverse := ht }
  exact d.all_words p hp

end OnePoint

namespace Kirillov.Lagrangian
open OnePoint
variable {K L D : Type*} [RCLike K] [LieRing L] [LieAlgebra K L]
    [NormedLieRing D] [NormedLieSpace K D] [FiniteDimensional K L] [FiniteDimensional K D]
    {i : L →ₗ⁅K⁆ D} {B : LinearMap.BilinForm K D} (h : Lagrangian i B)

include h in
theorem lower (a U : Submodule K D) (xs : List D) (δ : ℕ)
    (ht : range i.toLinearMap ⊔ (range i.toLinearMap).map (innerWord K xs) ⊔ a = ⊤)
    (hU : U ≤ range i.toLinearMap)
    (hV : U ≤ (range i.toLinearMap).map (innerWord K xs))
    (ha : ∀ x ∈ a, ∀ y ∈ U, ⁅x,y⁆ ∈ U) (hd : δ ≤ finrank K U) :
    δ ≤ index K L := by
  have hδ := hd.trans ((Submodule.finrank_mono hU).trans (finrank_range_le i.toLinearMap))
  apply h.index_ge_of_expEnd hδ
  intro x p hp
  exact (jets_of_transverse i a U xs δ ht hU hV ha hd p hp).exp x

include h in
theorem lower_cartan {a : Submodule K D} {δ : ℕ} (xs : List D)
    (ha : ∀ x ∈ a, ∀ y ∈ a, ⁅x,y⁆ = 0)
    (ht : Transverse.Conclusion (range i.toLinearMap) a (innerWord K xs) δ) :
    δ ≤ index K L := by
  apply h.lower a _ xs δ ht.transverse inf_le_left inf_le_right _ ht.dimension.ge
  intro x hx y hy
  rw [ha x hx y (ht.common_le hy)]
  exact Submodule.zero_mem _

end Kirillov.Lagrangian
end Seaweed
