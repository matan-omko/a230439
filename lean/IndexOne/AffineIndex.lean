import IndexOne.Kirillov
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Index of commuting one-dimensional weight spaces

An abelian algebra H acts diagonally on an abelian ideal with independent
weights. Every coadjoint stabilizer contains the common kernel of the
weights. A functional taking the value one on each weight vector has
precisely that kernel as its stabilizer.
-/
namespace Seaweed.Kirillov
open Module LinearMap

variable {K L H ι S : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup H] [Module K H]

theorem affine_functional (x : S → L) (hx : LinearIndependent K x) :
    ∃ f : Dual K L, ∀ s, f (x s) = 1 := by
  let b := Basis.span hx
  obtain ⟨f,hf⟩ := ((b.constr K) (fun _ => (1 : K))).exists_extend
  refine ⟨f,fun s => ?_⟩
  rw [← Basis.span_apply hx s]
  exact (LinearMap.congr_fun hf (b s)).trans (b.constr_basis K _ s)

variable [Fintype S]
  (h : H →ₗ[K] L) (x : S → L)
  (hs : range h ⊔ Submodule.span K (Set.range x) = ⊤)

include hs in
private theorem affine_split (z : L) : ∃ (u : H) (c : S → K), h u + ∑ s, c s • x s = z := by
  have hz : z ∈ range h ⊔ Submodule.span K (Set.range x) := hs.symm ▸ Submodule.mem_top
  obtain ⟨_,⟨u,rfl⟩,v,hv,hz⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv
  exact ⟨u,c,hz⟩

variable (w : H →ₗ[K] S → K)
  (hact : ∀ u s, ⁅h u,x s⁆ = w u s • x s)
  (hh : ∀ u v, ⁅h u,h v⁆ = 0)
  (xx : ∀ s t, ⁅x s,x t⁆ = 0)

include hs hact hh in
private theorem affine_lower (f : Dual K L) : (ker w).map h ≤ stabilizer f := by
  rintro _ ⟨u,hu,rfl⟩
  apply mem_stabilizer.mpr
  intro z
  obtain ⟨v,c,rfl⟩ := affine_split h x hs z
  have hw : w u = 0 := mem_ker.mp hu
  simp only [lie_add,hh,lie_sum,lie_smul,hact,hw,Pi.zero_apply,zero_smul,smul_zero,
    Finset.sum_const_zero,zero_add,map_zero]

include hs hact hh xx in
private theorem affine_upper (hw : Function.Surjective w) (f : Dual K L)
    (hf : ∀ s, f (x s) = 1) : stabilizer f ≤ (ker w).map h := by
  classical
  intro z hz
  obtain ⟨u,c,rfl⟩ := affine_split h x hs z
  have hb := mem_stabilizer.mp hz
  have hc (s : S) : c s = 0 := by
    obtain ⟨v,hv⟩ := hw (fun j => if j = s then 1 else 0)
    have h' := hb (h v)
    rw [← lie_skew,map_neg,neg_eq_zero,lie_add,hh,zero_add,lie_sum] at h'
    simpa [lie_smul,hact,hv,ite_smul,hf,map_sum,map_smul] using h'
  refine ⟨u,mem_ker.mpr ?_,by simp [hc]⟩
  funext s
  have h' := hb (x s)
  simpa [lie_add,sum_lie,smul_lie,xx,hact,hf] using h'

/-- The weights jointly map onto the space of all scalars on the root lines.
No relation between the dimensions of H and L is assumed. -/
theorem index_abelian_weights [FiniteDimensional K H] [FiniteDimensional K L]
    (h : H →ₗ[K] L) (x : S → L) (w : H →ₗ[K] S → K)
    (hi : Function.Injective h) (hx : LinearIndependent K x)
    (hw : Function.Surjective w)
    (hs : range h ⊔ Submodule.span K (Set.range x) = ⊤)
    (hact : ∀ u s, ⁅h u,x s⁆ = w u s • x s)
    (hh : ∀ u v, ⁅h u,h v⁆ = 0)
    (xx : ∀ s t, ⁅x s,x t⁆ = 0) :
    index K L = finrank K H - Fintype.card S := by
  have hdim : finrank K ((ker w).map h) = finrank K H - Fintype.card S := by
    rw [← (Submodule.equivMapOfInjective h hi (ker w)).finrank_eq]
    have he := w.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hw,finrank_top,finrank_pi] at he
    omega
  rw [← hdim]
  apply le_antisymm
  · obtain ⟨f,hf⟩ := affine_functional x hx
    exact (index_le f).trans (Submodule.finrank_mono (affine_upper h x hs w hact hh xx hw f hf))
  · obtain ⟨f,hf⟩ := index_attained K L
    rw [← hf]
    exact Submodule.finrank_mono (affine_lower h x hs w hact hh f)

/-- A separate diagonal coordinate acts on each root line. -/
theorem index_affine [FiniteDimensional K L] [Fintype ι]
    (h : (ι → K) →ₗ[K] L) (x : S → L) (a : S ↪ ι)
    (hi : Function.Injective h) (hx : LinearIndependent K x)
    (hs : range h ⊔ Submodule.span K (Set.range x) = ⊤)
    (hact : ∀ u s, ⁅h u,x s⁆ = u (a s) • x s)
    (hh : ∀ u v, ⁅h u,h v⁆ = 0)
    (xx : ∀ s t, ⁅x s,x t⁆ = 0) :
    index K L = Fintype.card ι - Fintype.card S := by
  let w : (ι → K) →ₗ[K] S → K :=
    { toFun := fun u s => u (a s), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hw : Function.Surjective w :=
    fun f => ⟨Function.extend a f 0,funext (a.injective.extend_apply f 0)⟩
  rw [index_abelian_weights h x w hi hx hw hs hact hh xx,finrank_pi]

end Seaweed.Kirillov
