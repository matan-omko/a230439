import IndexOne.MinorLimitRank
import IndexOne.LieMinorsBase

/-!
# Evaluation of minors on the projected map

The annihilating duals used by the polynomial action are precisely the
functionals on the quotient. The rank bound follows already from a lower
bound on the intersection dimension, without invertibility of the action.
-/

namespace Seaweed.LieDeriv
open Module LinearMap Kirillov.MinorLimit

variable {K L D : Type*} [Field K] [AddCommGroup L] [Module K L]
    [AddCommGroup D] [Module K D] (f : L →ₗ[K] D) (U : Submodule K D) (Z : End K D)

theorem vanish_iff_test (k : ℕ) :
    (∀ p ∈ minors (range f) U k, ev Z p = 0) ↔ Test (U.mkQ.comp (Z.comp f)) k := by
  constructor
  · intro h u v
    have hm := h _ (minor_mem (range f) U (fun j => f (u j))
      (fun i => (v i).comp U.mkQ) (fun j => ⟨u j, rfl⟩) (by
        intro i y hy
        rw [comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hy, map_zero]))
    rw [ev_minor] at hm
    exact hm
  · intro h
    apply vanish_minors
    intro u v hu hv
    choose a ha using fun j => (show ∃ l : L, f l = u j from hu j)
    let b := fun i => U.liftQ (v i) (show U ≤ ker (v i) from
      fun _ hy => mem_ker.mpr (hv i _ hy))
    rw [ev_minor]
    have hm := h a b
    simpa only [b, comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, ha] using hm

variable [FiniteDimensional K D] [FiniteDimensional K L]

theorem vanish_of_inter (δ : ℕ) (hδ : δ ≤ finrank K (U ⊓ (range f).map Z : Submodule K D)) :
    ∀ p ∈ minors (range f) U (finrank K L - δ + 1), ev Z p = 0 := by
  have hk : δ ≤ finrank K (ker (U.mkQ.comp (Z.comp f))) := by
    rw [ker_comp, Submodule.ker_mkQ]
    apply le_trans _ (Submodule.finrank_map_le (Z.comp f) _)
    rw [Submodule.map_comap_eq, range_comp, inf_comm]
    exact hδ
  exact (vanish_iff_test f U Z _).mpr
    ((test_iff_ker _ (hk.trans (Submodule.finrank_le _))).mpr hk)

theorem vanish_of_le_range (δ : ℕ) (hU : U ≤ (range f).map Z) (hδ : δ ≤ finrank K U) :
    ∀ p ∈ minors (range f) U (finrank K L - δ + 1), ev Z p = 0 := by
  apply vanish_of_inter
  rw [inf_eq_left.mpr hU]
  exact hδ

end Seaweed.LieDeriv
