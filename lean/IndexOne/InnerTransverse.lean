import IndexOne.LieLower
import IndexOne.TorusAction
import IndexOne.TransverseCoordinates

/-!
# An inner word attaining the classical transverse defect

An exchange word supplies the unscaled transformation. One more
exponential realizes the scaling selected by the determinant argument.
-/

namespace Seaweed.Transverse
open Module LinearMap Seaweed.Classical Seaweed.Weyl

theorem inner_conclusion {K : Type} [RCLike K]
    {r : ℕ} {U V : RootSpan K r} (P : RootSpace K r ≃ₗ[K] Dual K (RootSpace K r))
    (hU : IsCompl U (orth P U)) (hV : IsCompl V (orth P V))
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : (ι → K) →ₗ[K] (κ → K)) (A : (ι → K) ≃ₗ[K] (κ → K))
    (B : (κ → K) →ₗ[K] (ι → K)) (dx : ι → ℕ) (dy : κ → ℕ)
    {D : Type*} [NormedLieRing D] [NormedLieSpace K D] [FiniteDimensional K D]
    {Q a : Submodule K D}
    (e : D ≃ₗ[K] Double (RootSpace K r) (ι → K) (κ → K))
    (hQ : Q.map e.toLinearMap = q (RootSpace K r) C)
    (ha : a.map e.toLinearMap = cartan K (RootSpace K r) (ι → K) (κ → K))
    (hx : ∀ i, 0 < dx i)
    (h : D) (hdiag : ∀ x : D, e ⁅h,x⁆ = (0, (fun i => (dx i : K) * (e x).2.1 i),
      fun j => -(dy j : K) * (e x).2.2 j))
    (xs : List D)
    (hw : OnePoint.innerWord K xs =
      e.symm.conj (exchange (reflection P hU) (reflection P hV) A.toLinearMap B)) :
    ∃ ys : List D, Conclusion Q a (OnePoint.innerWord K ys) (rankIndex K U V) := by
  obtain ⟨z,hz,hc⟩ := exists_classical P hU hV C A B dx dy e hQ ha hx
  obtain ⟨t,ht⟩ := exp_scaled e h dx dy hdiag z hz
  refine ⟨t • h :: xs, ?_⟩
  rw [OnePoint.inner_cons,ht,hw]
  rw [LinearEquiv.conj_comp] at hc
  exact hc

end Seaweed.Transverse
