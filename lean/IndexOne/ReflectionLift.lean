import IndexOne.LieComm
import IndexOne.NormedLieSpace
import IndexOne.InnerNil
import IndexOne.ReflectionProductBase
import Mathlib.Tactic.Module

/-!
# Realizing Cartan reflections by products of exponentials

An sl₂ triple determines a product of three inner exponentials realizing
the associated reflection on the Cartan subspace. The proof uses the
nilpotence of adjoints only on the individual input vectors.
-/

noncomputable section
namespace Seaweed.LieDeriv
open Module

variable {K D H : Type*} [RCLike K] [NormedLieRing D] [NormedLieSpace K D]
    [AddCommGroup H] [Module K H]

/-- Opposite root vectors normalized by their coroot. -/
structure Triple (J : H →ₗ[K] D) where
  x : D
  y : D
  h : H
  α : Dual K H
  bracket : ⁅x,y⁆ = J h
  pos : ∀ v, ⁅J v,x⁆ = α v • x
  neg : ∀ v, ⁅J v,y⁆ = -α v • y
  norm : α h = 2

namespace Triple
variable {J : H →ₗ[K] D} (t : Triple J) [FiniteDimensional K D]

theorem exp_pos (v : H) : expEnd (adj K D t.x) (J v) = J v - t.α v • t.x := by
  have h : ⁅t.x,J v⁆ = -(t.α v • t.x) := by rw [← lie_skew,t.pos]
  rw [expEnd_nil3] <;> simp only [adj_apply,h,lie_neg,lie_smul,lie_self,smul_zero,neg_zero,
    lie_zero,add_zero,sub_eq_add_neg]

theorem exp_pos_self : expEnd (adj K D t.x) t.x = t.x := by
  rw [expEnd_nil3] <;> simp only [adj_apply,lie_self,lie_zero,smul_zero,add_zero]

theorem exp_neg (v : H) : expEnd (adj K D (-t.y)) (J v) = J v - t.α v • t.y := by
  have h : ⁅-t.y,J v⁆ = -(t.α v • t.y) := by rw [neg_lie,lie_skew,t.neg,neg_smul]
  have h' : ⁅-t.y,t.y⁆ = 0 := by rw [neg_lie,lie_self,neg_zero]
  rw [expEnd_nil3] <;> simp only [adj_apply,h,lie_neg,lie_smul,h',smul_zero,
    neg_zero,lie_zero,add_zero,sub_eq_add_neg]

theorem exp_neg_pos : expEnd (adj K D (-t.y)) t.x = t.x + J t.h - t.y := by
  have h : ⁅-t.y,t.x⁆ = J t.h := by rw [neg_lie,lie_skew,t.bracket]
  have h' : ⁅-t.y,J t.h⁆ = -(2:K) • t.y := by rw [neg_lie,lie_skew,t.neg,t.norm]
  have h'' : ⁅-t.y,t.y⁆ = 0 := by rw [neg_lie,lie_self,neg_zero]
  rw [expEnd_nil3]
  · simp only [adj_apply,h,h',neg_smul,smul_neg,smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2:K) ≠ 0),one_smul,sub_eq_add_neg]
  · simp only [adj_apply,h,h',lie_smul,h'',smul_zero]

/-- The three exponential factors of a lift of a simple reflection. -/
def word : List D := [t.x,-t.y,t.x]

theorem reflect (v : H) :
    (expEnd (adj K D t.x) * expEnd (adj K D (-t.y)) * expEnd (adj K D t.x)) (J v) =
      J (v - t.α v • t.h) := by
  simp only [End.mul_apply,exp_pos t,exp_neg t,map_sub,map_smul,
    exp_neg_pos t,map_add,exp_pos_self t,t.norm]
  module

/-- Reflection induced on the Cartan. -/
def action : End K H := Weyl.simple t.h t.α

theorem realize_one (v : H) :
    (t.word.map (fun x => expEnd (adj K D x))).prod (J v) = J (t.action v) := by
  simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    ← mul_assoc]
  exact t.reflect v

/-- Concatenate triples in the same order as the Cartan reflections. -/
theorem realize (ts : List (Triple J)) (v : H) :
    ((ts.flatMap word).map (fun x => expEnd (adj K D x))).prod (J v) =
      J ((ts.map action).prod v) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,List.map_append,List.prod_append,End.mul_apply,ih,
      t.realize_one,List.map_cons,List.prod_cons,End.mul_apply]

/-- Indexed version for prescribed coroots and roots. -/
theorem realize_indexed {ι : Type*} (h : ι → H) (α : ι → Dual K H)
    (tr : ι → Triple J) (hh : ∀ i, (tr i).h = h i) (hα : ∀ i, (tr i).α = α i)
    (l : List ι) :
    ∃ xs : List D, ∀ v : H, (xs.map (fun x => expEnd (adj K D x))).prod (J v) =
      J ((l.map fun i => Weyl.simple (h i) (α i)).prod v) := by
  refine ⟨(l.map tr).flatMap word,fun v => ?_⟩
  rw [realize,List.map_map]
  simp only [Function.comp_def,action,hh,hα]

/-- A prescribed product of Cartan maps lifts if each factor has a triple. -/
theorem realize_factors {ι : Type*} (s : ι → End K H) (l : List ι)
    (hs : ∀ i ∈ l, ∃ t : Triple J, t.action = s i) :
    ∃ xs : List D, ∀ v : H, (xs.map (fun x => expEnd (adj K D x))).prod (J v) =
      J ((l.map s).prod v) := by
  induction l with
  | nil => exact ⟨[],fun _ => rfl⟩
  | cons i l ih =>
    obtain ⟨t,ht⟩ := hs i List.mem_cons_self
    obtain ⟨xs,hxs⟩ := ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    refine ⟨t.word ++ xs,fun v => ?_⟩
    rw [List.map_append,List.prod_append,End.mul_apply,hxs,t.realize_one,ht,
      List.map_cons,List.prod_cons,End.mul_apply]

end Triple
end Seaweed.LieDeriv
end
