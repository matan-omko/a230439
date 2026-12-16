import Mathlib.LinearAlgebra.Span.Basic

/-!
# Vanishing under left and right differentiation

This is the operator argument in §4 of LieInput.md. The module E may be a
space of polynomials, P the span of minors, D the doubled Lie algebra, and H
the parameter set where the three classes of directions span D. No topology
is needed for the word induction. The Cartan differentiation rule is a
hypothesis about functions vanishing on the whole parameter set.

The final transport lemma isolates a separate one-variable hypothesis for
moving between evaluations. It does not assume a chart on any Lie group.
-/
namespace Seaweed.LieWords
open Module

/-- The identities needed for the induction. The bracket is only used as a
direction in D. No additional identities for it are required. -/
structure Data (K D E H : Type*) [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup E] [Module K E] where
  q : Submodule K D
  a : Submodule K D
  P : Submodule K E
  L : D →ₗ[K] End K E
  R : D →ₗ[K] End K E
  ev : H → E →ₗ[K] K
  g : H → D →ₗ[K] D
  bracket : D → D → D
  commLL : ∀ x y f, L x (L y f) = L y (L x f) - L (bracket x y) f
  commRL : ∀ x y f, R x (L y f) = L y (R x f)
  left : ∀ x ∈ q, ∀ f ∈ P, L x f ∈ P
  right : ∀ x ∈ q, ∀ f ∈ P, R x f ∈ P
  vanish : ∀ f ∈ P, ∀ h, ev h f = 0
  swap : ∀ h y f, ev h (L (g h y) f) = ev h (R y f)
  cartan : ∀ x ∈ a, ∀ f, (∀ h, ev h f = 0) → ∀ h, ev h (L x f) = 0
  transverse : ∀ h, q ⊔ q.map (g h) ⊔ a = ⊤

variable {K D E H : Type*} [Field K] [AddCommGroup D] [Module K D]
  [AddCommGroup E] [Module K E]

/-- The first entry acts outermost. -/
def word {α : Type*} (T : α → End K E) : List α → E → E
  | [], f => f
  | x :: w, f => T x (word T w f)

namespace Data
variable (d : Data K D E H)

/-- One additional left derivative in an arbitrary direction, then span. -/
def nextSpace (S : Submodule K E) : Submodule K E :=
  Submodule.span K {v | ∃ x f, f ∈ S ∧ d.L x f = v}

theorem mem_next (S : Submodule K E) (x : D) {f : E} (hf : f ∈ S) :
    d.L x f ∈ d.nextSpace S := Submodule.subset_span ⟨x,f,hf,rfl⟩

/-- Simultaneous stability and vanishing on all parameters. -/
structure Good (S : Submodule K E) : Prop where
  left : ∀ x ∈ d.q, ∀ f ∈ S, d.L x f ∈ S
  right : ∀ x ∈ d.q, ∀ f ∈ S, d.R x f ∈ S
  vanish : ∀ f ∈ S, ∀ h, d.ev h f = 0

theorem good_base : d.Good d.P := ⟨d.left,d.right,d.vanish⟩

/-- First differentiate in the three classes of directions at h. Only the
Cartan step uses vanishing for *all* parameters. -/
theorem vanish_deriv {S : Submodule K E} (hs : d.Good S) (f : E) (hf : f ∈ S)
    (h : H) (x : D) : d.ev h (d.L x f) = 0 := by
  have hx : x ∈ d.q ⊔ d.q.map (d.g h) ⊔ d.a := by rw [d.transverse]; exact Submodule.mem_top
  obtain ⟨z,hz,t,ht,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hv
  simp only [map_add, LinearMap.add_apply, d.swap, hs.vanish _ (hs.left u hu f hf),
    hs.vanish _ (hs.right y hy f hf), d.cartan t ht f (hs.vanish f hf), add_zero]

/-- Commuting an operator in q through a new left derivative preserves
stability. The bracket term is a single left derivative of an element of S. -/
theorem good_next {S : Submodule K E} (hs : d.Good S) : d.Good (d.nextSpace S) := by
  constructor
  · intro x hx
    suffices d.nextSpace S ≤ (d.nextSpace S).comap (d.L x) from fun _ hf => this hf
    apply Submodule.span_le.mpr
    rintro _ ⟨y,f,hf,rfl⟩
    change d.L x (d.L y f) ∈ d.nextSpace S
    rw [d.commLL]
    exact (d.nextSpace S).sub_mem (d.mem_next S y (hs.left x hx f hf)) (d.mem_next S _ hf)
  · intro x hx
    suffices d.nextSpace S ≤ (d.nextSpace S).comap (d.R x) from fun _ hf => this hf
    apply Submodule.span_le.mpr
    rintro _ ⟨y,f,hf,rfl⟩
    change d.R x (d.L y f) ∈ d.nextSpace S
    rw [d.commRL]
    exact d.mem_next S y (hs.right x hx f hf)
  · intro v hv h
    have hker : d.nextSpace S ≤ LinearMap.ker (d.ev h) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,f,hf,rfl⟩
      exact LinearMap.mem_ker.mpr (d.vanish_deriv hs f hf h x)
    exact LinearMap.mem_ker.mp (hker hv)

/-- All left words vanish at each member of the family. -/
theorem vanish_word (f : E) (hf : f ∈ d.P) (w : List D) (h : H) :
    d.ev h (word d.L w f) = 0 := by
  have aux : ∃ S, d.Good S ∧ word d.L w f ∈ S := by
    induction w with
    | nil => exact ⟨d.P,d.good_base,hf⟩
    | cons x w ih =>
      obtain ⟨S,hs,hw⟩ := ih
      exact ⟨d.nextSpace S,d.good_next hs,d.mem_next S x hw⟩
  obtain ⟨S,hs,hw⟩ := aux
  exact hs.vanish _ hw h

/-- Vanishing of the whole collection at a single evaluation. -/
def VanishAt (u : E →ₗ[K] K) (f : E) : Prop := ∀ w : List D, u (word d.L w f) = 0

theorem vanish_at (h : H) (f : E) (hf : f ∈ d.P) : d.VanishAt (d.ev h) f :=
  fun w => d.vanish_word f hf w h

theorem vanish_left {u : E →ₗ[K] K} {f : E} (hf : d.VanishAt u f) (x : D) :
    d.VanishAt u (d.L x f) := by
  intro w
  have he : word d.L w (d.L x f) = word d.L (w ++ [x]) f := by
    induction w with
    | nil => rfl
    | cons y w ih => simp only [word,List.cons_append,ih]
  rw [he]
  exact hf _

theorem vanish_right (h : H) {f : E} (hf : d.VanishAt (d.ev h) f) (x : D) :
    d.VanishAt (d.ev h) (d.R x f) := by
  intro w
  have he : word d.L w (d.R x f) = d.R x (word d.L w f) := by
    induction w with
    | nil => rfl
    | cons y w ih => simp only [word,ih,d.commRL]
  rw [he,← d.swap]
  exact hf (d.g h x :: w)

/-- Arbitrary mixed words also vanish. Use inl for left and inr for right. -/
theorem vanish_mixed (f : E) (hf : f ∈ d.P) (w : List (D ⊕ D)) (h : H) :
    d.ev h (word (Sum.elim d.L d.R) w f) = 0 := by
  have hall : d.VanishAt (d.ev h) (word (Sum.elim d.L d.R) w f) := by
    induction w with
    | nil => exact d.vanish_at h f hf
    | cons x w ih =>
      cases x with
      | inl x => exact d.vanish_left ih x
      | inr x => exact d.vanish_right h ih x
  exact hall []

/-- One transport step. For a left exponential curve this is the implication
from vanishing of all derivatives at the start to vanishing at the end. -/
def Step (u v : E →ₗ[K] K) : Prop :=
  ∃ x : D, ∀ f : E, (∀ n : ℕ, u ((d.L x ^ n) f) = 0) → v f = 0

theorem transport {u v : E →ₗ[K] K} (hs : d.Step u v) {f : E} (hf : d.VanishAt u f) :
    d.VanishAt v f := by
  obtain ⟨x,hx⟩ := hs
  intro w
  apply hx
  intro n
  have he : (d.L x ^ n) (word d.L w f) = word d.L (List.replicate n x ++ w) f := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',End.mul_apply,ih,List.replicate_succ,List.cons_append,word]
  rw [he]
  exact hf _

/-- Undo a finite product of curves and move on to any further endpoint
using only the single-step hypothesis. -/
theorem vanish_chain (h : H) {v : E →ₗ[K] K}
    (path : Relation.ReflTransGen d.Step (d.ev h) v) (f : E) (hf : f ∈ d.P) :
    d.VanishAt v f := by
  induction path with
  | refl => exact d.vanish_at h f hf
  | tail _ hs ih => exact d.transport hs ih

end Data
end Seaweed.LieWords
