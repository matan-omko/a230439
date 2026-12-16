import IndexOne.InnerTransverse
import IndexOne.RealizeCartan
import IndexOne.WeylExchange
import IndexOne.DoubleFormTrace
import IndexOne.CascadeLimitFamily
import IndexOne.LieTransfer

/-!
# The Lie index theorem from split root data

The two independent arguments meet here. The upper bound uses the
signed root basis and pairing of layers. The lower bound uses the
doubled Levi decomposition, the sl₂ triples and positive weights.

All assumptions in LowerData describe brackets, subspaces, pairings,
coordinates or finite lists of roots. There is no assumption on the
rank of a Kirillov form or on the index of any Lie algebra.
-/
noncomputable section
namespace Seaweed
open Module LinearMap Transverse Seaweed.Classical

/-- A finite-dimensional normed Lie algebra for the two Levi factors. -/
structure DoubleLie (K : Type) [RCLike K] where
  space : Type
  [ring : NormedLieRing space]
  [module : NormedLieSpace K space]
  [fd : FiniteDimensional K space]

attribute [instance] DoubleLie.ring DoubleLie.module DoubleLie.fd

/-- Coordinates for an embedding into the two Levi factors. The last
two coordinates carry the positive and negative weights of the grading
element, respectively. The two frames are orthogonal root systems in
the spans U and V, and their normalized opposite vectors are sl₂ triples. -/
structure LowerData (K L : Type) [RCLike K] [LieRing L] [LieAlgebra K L]
    {r : ℕ} (U V : RootSpan K r) where
  D : DoubleLie K
  ι : Type
  κ : Type
  I : Type
  J : Type
  [fi : Fintype ι]
  [fk : Fintype κ]
  [fI : Fintype I]
  [fJ : Fintype J]
  e : D.space ≃ₗ[K] Double (RootSpace K r) (ι → K) (κ → K)
  i : L →ₗ⁅K⁆ D.space
  inj : Function.Injective i
  C : (ι → K) →ₗ[K] (κ → K)
  graph : (range i.toLinearMap).map e.toLinearMap = q (RootSpace K r) C
  P : RootSpace K r ≃ₗ[K] Dual K (RootSpace K r)
  sym : ∀ x y, P x y = P y x
  R : (ι → K) ≃ₗ[K] Dual K (κ → K)
  skew : ∀ x y, R x (C y) + R y (C x) = 0
  inv : ∀ x y z, DoubleForm.form P R e ⁅x,y⁆ z = DoubleForm.form P R e x ⁅y,z⁆
  abelian : ∀ x y : RootSpace K r × RootSpace K r, ⁅e.symm (x,0),e.symm (y,0)⁆ = 0
  u : I → RootSpace K r
  v : J → RootSpace K r
  α : I → Dual K (RootSpace K r)
  β : J → Dual K (RootSpace K r)
  left : Weyl.Frame P U u α
  right : Weyl.Frame P V v β
  triples : HasTriples e u α v β
  h : D.space
  dx : ι → ℕ
  dy : κ → ℕ
  pos : ∀ j, 0 < dx j
  neg : ∀ j, 0 < dy j
  first : (e h).1.1 ∈ U
  second : (e h).1.2 ∈ V
  grades : ∀ x : D.space, e ⁅h,x⁆ =
    (0, (fun j => (dx j : K) * (e x).2.1 j), fun j => -(dy j : K) * (e x).2.2 j)

attribute [instance] LowerData.fi LowerData.fk LowerData.fI LowerData.fJ

namespace LowerData
variable {K L : Type} [RCLike K] [LieRing L] [LieAlgebra K L]
  {r : ℕ} {U V : RootSpan K r} (d : LowerData K L U V)

def a : Submodule K d.D.space :=
  (cartan K (RootSpace K r) (d.ι → K) (d.κ → K)).comap d.e.toLinearMap

theorem a_map :
    d.a.map d.e.toLinearMap = cartan K (RootSpace K r) (d.ι → K) (d.κ → K) := by
  rw [a, Submodule.map_comap_eq, range_eq_top.mpr (show Function.Surjective d.e.toLinearMap
    from d.e.surjective), top_inf_eq]

theorem a_comm : ∀ x ∈ d.a, ∀ y ∈ d.a, ⁅x,y⁆ = 0 := by
  intro x hx y hy
  have h (z : d.D.space) (hz : z ∈ d.a) : d.e.symm ((d.e z).1,0) = z := by
    have he : (d.e z).2 = 0 := hz
    rw [← he, Prod.mk.eta, d.e.symm_apply_apply]
  have eq := d.abelian (d.e x).1 (d.e y).1
  rwa [h x hx,h y hy] at eq

theorem lagrangian : Kirillov.Lagrangian d.i (DoubleForm.form d.P d.R d.e) :=
  DoubleForm.lagrangian d.P d.R d.e d.C d.i d.inj d.graph d.skew d.inv

theorem position : ∃ xs : List d.D.space,
    Conclusion (range d.i.toLinearMap) d.a (OnePoint.innerWord K xs) (rankIndex K U V) := by
  classical
  have hu := d.left.isCompl d.sym
  have hv := d.right.isCompl d.sym
  obtain ⟨xs,hxs⟩ := realize_cartan d.e d.left d.right d.sym hu hv d.triples
  obtain ⟨A,B,hW⟩ := prod_exchange_of_mem d.e d.h d.dx d.dy d.pos d.neg d.grades
    d.P hu hv xs hxs d.first d.second
  exact inner_conclusion d.P hu hv d.C A B d.dx d.dy d.e d.graph d.a_map d.pos
    d.h d.grades xs hW

include d in
theorem lower [FiniteDimensional K L] : rankIndex K U V ≤ Kirillov.index K L := by
  obtain ⟨xs,ht⟩ := d.position
  exact d.lagrangian.lower_cartan xs d.a_comm ht

end LowerData

namespace Family
variable {K L : Type} [RCLike K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Equality for a split algebra with root basis and doubled Levi data. -/
theorem index_from_roots {X : Family} {r : ℕ} {p : Pair r}
    (hi : CascadeLimit.UpperData L K X r p)
    (lo : LowerData K L (spans K X r p.1) (spans K X r p.2)) :
    Kirillov.index K L = index K X r p := by
  apply le_antisymm hi.upper
  have h := lo.lower
  rw [spans_eq,spans_eq,rankIndex_eq,← index_eq] at h
  exact h

end Family
end Seaweed
