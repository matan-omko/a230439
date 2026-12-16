import IndexOne.LineLagrangian
import IndexOne.LineGraph
import IndexOne.LineFrame
import IndexOne.LineGraded

/-!
# The lower bound on the index of every type A matrix seaweed

The two principal block projections give a Lagrangian embedding.
Use the reflection in each reversal arc and the grading by signed
displacements to construct the single inner transformation required
by the minor argument.
-/
noncomputable section
namespace Seaweed.Standard.Line
open Family Module LinearMap Transverse Seaweed.Classical
variable (K : Type) [RCLike K] {r : ℕ} (p : Pair r)

def diagonals : Submodule K (Both K p) :=
  (cartan K (H K r) (Signed p → K) (Signed p → K)).comap (coords K p).toLinearMap

theorem diagonal_image :
    (diagonals K p).map (coords K p).toLinearMap =
      cartan K (H K r) (Signed p → K) (Signed p → K) := by
  rw [diagonals,Submodule.map_comap_eq,range_eq_top.mpr
    (show Function.Surjective (coords K p).toLinearMap from (coords K p).surjective),top_inf_eq]

theorem diagonal_comm : ∀ x ∈ diagonals K p, ∀ y ∈ diagonals K p, ⁅x,y⁆ = 0 := by
  intro x hx y hy
  have h (z : Both K p) (hz : z ∈ diagonals K p) :
      (coords K p).symm ((coords K p z).1,0) = z := by
    have he : (coords K p z).2 = 0 := hz
    rw [← he,Prod.mk.eta,LinearEquiv.symm_apply_apply]
  have eq := cartan_abelian K p (coords K p x).1 (coords K p y).1
  rwa [h x hx,h y hy] at eq

set_option maxHeartbeats 1600000 in
theorem position : ∃ xs : List (Both K p),
    Conclusion (range (embed K p).toLinearMap) (diagonals K p) (OnePoint.innerWord K xs)
      (rankIndex K (spanA K r p.1) (spanA K r p.2)) := by
  classical
  have hu := (frame K p.1).isCompl (cartPair_sym K r)
  have hv := (frame K p.2).isCompl (cartPair_sym K r)
  obtain ⟨xs,hxs⟩ := realize_cartan (coords K p) (frame K p.1) (frame K p.2)
    (cartPair_sym K r) hu hv (triples K p)
  obtain ⟨A,B,hW⟩ := prod_exchange_of_mem (coords K p) (grade K p) (degree p) (degree p)
    (degree_pos p) (degree_pos p) (grades K p) (cartPair K r) hu hv xs hxs
    (first_mem K p) (second_mem K p)
  exact inner_conclusion (cartPair K r) hu hv (copy K p) A B (degree p) (degree p)
    (coords K p) (graph_eq K p) (diagonal_image K p) (degree_pos p) (grade K p)
    (grades K p) xs hW

theorem lower : Family.index K .A r p ≤ Family.lieIndex (family K) .A r p := by
  obtain ⟨xs,ht⟩ := position K p
  have h := (lagrangian K p).lower_cartan xs (diagonal_comm K p) ht
  change rankIndex K (Family.spans K .A r p.1) (Family.spans K .A r p.2) ≤ _ at h
  rw [Family.spans_eq,Family.spans_eq,rankIndex_eq,← Family.index_eq] at h
  exact h

end Seaweed.Standard.Line
