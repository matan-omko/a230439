import IndexOne.LieDerivBase
import IndexOne.LieMinorsDeriv

/-!
# Polynomial minors on an endomorphism space

The entries are the coordinates of the map from a subspace to the quotient
by another subspace. Arbitrary inputs and annihilating duals avoid choosing
bases. This allows one differentiated row or column to remain a generator.
-/

namespace Seaweed.LieDeriv
noncomputable section
open Module

variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D] {k : ℕ}

/-- The linear function on endomorphisms sending Z to ℓ (Z u). -/
def entry (u : D) (ℓ : Dual K D) : Dual K (End K D) :=
  ℓ.comp (LinearMap.applyₗ u)

@[simp] theorem entry_apply (u : D) (ℓ : Dual K D) (Z : End K D) :
    entry u ℓ Z = ℓ (Z u) := rfl

/-- The determinant polynomial, with the input vectors indexing columns. -/
def minor (u : Fin k → D) (ℓ : Fin k → Dual K D) : poly K D :=
  (Matrix.of fun i j => var (entry (u j) (ℓ i))).det

theorem ev_minor (Z : End K D) (u : Fin k → D) (ℓ : Fin k → Dual K D) :
    ev Z (minor u ℓ) = (Matrix.of fun i j => ℓ i (Z (u j))).det := by
  rw [minor, AlgHom.map_det]
  rfl

/-- The span of all k-minors of the projected map. -/
def minors (q U : Submodule K D) (k : ℕ) : Submodule K (poly K D) :=
  Submodule.span K {f | ∃ (u : Fin k → D) (ℓ : Fin k → Dual K D),
    (∀ j, u j ∈ q) ∧ (∀ i y, y ∈ U → ℓ i y = 0) ∧ minor u ℓ = f}

theorem minor_mem (q U : Submodule K D) (u : Fin k → D) (ℓ : Fin k → Dual K D)
    (hu : ∀ j, u j ∈ q) (hl : ∀ i y, y ∈ U → ℓ i y = 0) :
    minor u ℓ ∈ minors q U k :=
  Submodule.subset_span ⟨u, ℓ, hu, hl, rfl⟩

theorem vanish_minors (Z : End K D) (q U : Submodule K D) (k : ℕ)
    (h : ∀ (u : Fin k → D) (ℓ : Fin k → Dual K D),
      (∀ j, u j ∈ q) → (∀ i y, y ∈ U → ℓ i y = 0) → ev Z (minor u ℓ) = 0)
    (f : poly K D) (hf : f ∈ minors q U k) : ev Z f = 0 := by
  have he : minors q U k ≤ LinearMap.ker (ev Z).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, ℓ, hu, hl, rfl⟩
    exact LinearMap.mem_ker.mpr (h u ℓ hu hl)
  exact LinearMap.mem_ker.mp (he hf)

variable (δ : Derivation K (poly K D) (poly K D)) (A : End K D)

/-- A left derivative replaces a dual by its precomposition with A. -/
theorem deriv_minor_left
    (h : ∀ ell : Dual K (End K D), δ (var ell) = var (ell.comp (LinearMap.mulLeft K A)))
    (u : Fin k → D) (ℓ : Fin k → Dual K D) :
    δ (minor u ℓ) = ∑ i, minor u (Function.update ℓ i ((ℓ i).comp A)) := by
  unfold minor
  rw [deriv_det_row]
  refine Finset.sum_congr rfl fun i _ => congrArg Matrix.det ?_
  ext a b : 1
  rw [Matrix.updateRow_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
    Function.update_apply]
  by_cases ha : a = i
  · subst a
    rw [if_pos rfl, if_pos rfl, h]
    rfl
  · simp [ha]

/-- A right derivative replaces an input by its image under A. -/
theorem deriv_minor_right
    (h : ∀ ell : Dual K (End K D), δ (var ell) = var (ell.comp (LinearMap.mulRight K A)))
    (u : Fin k → D) (ℓ : Fin k → Dual K D) :
    δ (minor u ℓ) = ∑ j, minor (Function.update u j (A (u j))) ℓ := by
  unfold minor
  rw [deriv_det_col]
  refine Finset.sum_congr rfl fun j _ => congrArg Matrix.det ?_
  ext a b : 1
  rw [Matrix.updateCol_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
    Function.update_apply]
  by_cases hb : b = j
  · subst b
    rw [if_pos rfl, if_pos rfl, h]
    rfl
  · simp [hb]

end
end Seaweed.LieDeriv
