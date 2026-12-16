import IndexOne.LieWords

/-!
# A single-point vanishing theorem

Let P be stable on both sides by q. Suppose left a-words on P vanish at
g, and q + gq + a fills the algebra. Then every left word on P vanishes
at g. No neighborhood of g is needed, and a need not normalize q.

In degree n, shorter words already vanish. We may therefore commute
letters freely. Move q to the right and gq to the left. This leaves
only words in a.
-/

namespace Seaweed.OnePoint
open Module LieWords

structure Frame (K D E : Type*) [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup E] [Module K E] where
  q : Submodule K D
  a : Submodule K D
  P : Submodule K E
  S : Submodule K E
  L : D →ₗ[K] End K E
  R : D →ₗ[K] End K E
  ev : E →ₗ[K] K
  g : D →ₗ[K] D
  bracket : D → D → D
  commLL : ∀ x y f, L x (L y f) = L y (L x f) - L (bracket x y) f
  commRL : ∀ x y f, R x (L y f) = L y (R x f)
  left : ∀ x ∈ q, ∀ f ∈ P, L x f ∈ P
  right : ∀ x ∈ q, ∀ f ∈ P, R x f ∈ P
  contain : P ≤ S
  preserve : ∀ x ∈ a, ∀ f ∈ S, L x f ∈ S
  vanish : ∀ f ∈ S, ev f = 0
  swap : ∀ y f, ev (L (g y) f) = ev (R y f)
  transverse : q ⊔ q.map g ⊔ a = ⊤

namespace Frame
variable {K D E : Type*} [Field K] [AddCommGroup D] [Module K D]
  [AddCommGroup E] [Module K E] (d : Frame K D E)

def applyWord (w : List D) : End K E := (w.map d.L).prod

@[simp] theorem nil_apply (f : E) : d.applyWord [] f = f := rfl

@[simp] theorem cons_apply (x : D) (w : List D) (f : E) :
    d.applyWord (x::w) f = d.L x (d.applyWord w f) := rfl

theorem append_apply (u v : List D) (f : E) :
    d.applyWord (u ++ v) f = d.applyWord u (d.applyWord v f) := by
  rw [applyWord,List.map_append,List.prod_append]
  rfl

theorem commute_R (x : D) (w : List D) (f : E) :
    d.R x (d.applyWord w f) = d.applyWord w (d.R x f) := by
  induction w with
  | nil => rfl
  | cons y w ih => rw [cons_apply,d.commRL,ih,cons_apply]

def Short (n : ℕ) := ∀ w : List D, w.length < n →
  ∀ f ∈ d.P, d.ev (d.applyWord w f) = 0

theorem move_front {n : ℕ} (hs : d.Short n) (f : E) (hf : f ∈ d.P)
    (x : D) (u v : List D) (h : (u ++ v).length < n) :
    d.ev (d.applyWord (u ++ x :: v) f) = d.ev (d.applyWord (x :: (u ++ v)) f) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => rfl
  | append_singleton u y ih =>
    simp only [List.append_assoc,List.singleton_append] at h ⊢
    rw [← ih (y :: v) h, append_apply,cons_apply,cons_apply,d.commLL,
        map_sub,map_sub,append_apply,cons_apply,cons_apply]
    have hzero := hs (u ++ d.bracket y x :: v) (by simpa using h) f hf
    rw [append_apply,cons_apply] at hzero
    rw [hzero,sub_zero]

theorem vanishing {n : ℕ} (hs : d.Short n) (f : E) (hf : f ∈ d.P)
    (u v : List D) (h : (u ++ v).length = n) (hu : ∀ y ∈ u, y ∈ d.a) :
    d.ev (d.applyWord (u ++ v) f) = 0 := by
  induction v generalizing u with
  | nil =>
    rw [List.append_nil]
    apply d.vanish
    clear h
    induction u with
    | nil => exact d.contain hf
    | cons y u ih =>
      exact d.preserve y (hu y (by simp)) _
        (ih (fun z hz => hu z (by simp [hz])))
  | cons x v ih =>
    have hl : (u ++ v).length < n := by simp at h ⊢; omega
    have hx : x ∈ d.q ⊔ d.q.map d.g ⊔ d.a := by rw [d.transverse]; exact Submodule.mem_top
    obtain ⟨z,hz,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨p,hp,l,hl',rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hl'
    have ha : d.ev (d.applyWord (u ++ b :: v) f) = 0 := by
      have ht := ih (u ++ [b]) (by simpa using h)
        (by intro c hc; simp only [List.mem_append,List.mem_singleton] at hc
            exact hc.elim (hu c) (fun he => he.symm ▸ hb))
      simpa using ht
    have hg : d.ev (d.applyWord (u ++ d.g y :: v) f) = 0 := by
      rw [d.move_front hs f hf _ u v hl,cons_apply,d.swap,d.commute_R]
      exact hs _ hl _ (d.right y hy f hf)
    have hq : d.ev (d.applyWord (u ++ p :: v) f) = 0 := by
      rw [d.move_front hs f hf p u v hl]
      have ht := d.move_front hs f hf p (u ++ v) [] (by simpa using hl)
      rw [List.append_nil] at ht
      rw [← ht,append_apply,cons_apply,nil_apply]
      exact hs _ hl _ (d.left p hp f hf)
    rw [append_apply,cons_apply] at ha hg hq ⊢
    simp only [map_add,LinearMap.add_apply,hq,hg,ha,add_zero]

theorem all_words (f : E) (hf : f ∈ d.P) (w : List D) :
    d.ev (d.applyWord w f) = 0 := by
  have aux (n : ℕ) : d.Short n := by
    induction n with
    | zero => intro w h; omega
    | succ n ih =>
      intro v hv u hu
      by_cases h : v.length < n
      · exact ih v h u hu
      · exact d.vanishing ih u hu [] v (by simp; omega) (by simp)
  exact aux _ w (Nat.lt_succ_self _) f hf

end Frame
end Seaweed.OnePoint
