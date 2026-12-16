import IndexOne.BCDCoords
import IndexOne.BCDLayerBase

/-!
# Cartan action on every classical root vector

The reflected diagonal entry carries the opposite sign. In the odd
orthogonal case, the middle entry is zero over every field.
-/
noncomputable section
namespace Seaweed.Standard.Fold
open Module Family Matrix Seaweed.Classical

variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}

private theorem middle {m : Mat K .B r} (h : m ∈ cartanSpan K .B r) :
    diagCoord K .B r r m = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    have hr : r < size .B r := by simp [size]; omega
    rw [diagCoord,dif_pos hr]
    change diagonal K .B r j ⟨r,hr⟩ ⟨r,hr⟩ = 0
    simp (disch := omega) [diagonal,unit,mirror,size,if_neg]
  | zero => simp
  | add x y _ _ h g => simp [h,g]
  | smul c x _ h => simp [h]

theorem hm_mem (z : H K r) : hm K X z ∈ cartanSpan K X r :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

private theorem small (i : Fin r) : i.val < size X r := by
  cases X <;> simp [size] <;> omega

include hx
theorem diagCoord_diagonal (i j : Fin r) :
    diagCoord K X r i (diagonal K X r j) = if i = j then 1 else 0 := by
  have h := get_diagonal K X hx i j
  rw [get,dif_pos (small X i),dif_pos (small X i)] at h
  rw [diagCoord,dif_pos (small X i)]
  exact h

theorem diagCoord_hm (z : H K r) (i : Fin r) :
    diagCoord K X r i (hm K X z) = z (Pi.basisFun K (Fin r) i) := by
  simp [hm,map_sum,map_smul,diagCoord_diagonal K X hx]

theorem cartan_action {m : Mat K X r} (h : m ∈ cartanSpan K X r)
    (t : Tag r) (ht : Valid X t) :
    ⁅m,vec K X t⁆ = root K X t (fun i => diagCoord K X r i m) • vec K X t := by
  cases t with
  | diff i j =>
    simp only [vec,root,lie_sub,cartan_lie_unit h,LinearMap.sub_apply,
      cartan_mirror h hx (small X i),cartan_mirror h hx (small X j),coord_apply,
      smul_sub,neg_sub_neg]
  | plus i j =>
    simp only [vec,root,LinearMap.add_apply,coord_apply]
    split <;>
      simp only [lie_add,lie_sub,cartan_lie_unit h,LinearMap.sub_apply,
        cartan_mirror h hx (small X i),cartan_mirror h hx (small X j),sub_neg_eq_add,
        add_comm (diagCoord K X r i m),smul_add,smul_sub]
  | tip i =>
    change X = .B ∨ X = .C at ht
    rcases ht with rfl|rfl
    · simp only [vec,root,reduceCtorEq,if_false,lie_sub,cartan_lie_unit h,
        LinearMap.sub_apply,cartan_mirror h hx (small .B i),middle K h,
        sub_zero,zero_sub,neg_neg,coord_apply,smul_sub]
    · simp only [vec,root,if_true,cartan_lie_unit h,LinearMap.sub_apply,
        cartan_mirror h hx (small .C i),sub_neg_eq_add,LinearMap.smul_apply,
        coord_apply,smul_eq_mul,two_mul]

theorem action (i : Fin r) (t : Tag r) (ht : Valid X t) :
    ⁅diagonal K X r i,vec K X t⁆ =
      root K X t (Pi.basisFun K (Fin r) i) • vec K X t := by
  have he : (fun j : Fin r => diagCoord K X r j (diagonal K X r i)) =
      Pi.basisFun K (Fin r) i := by
    funext j
    simp [diagCoord_diagonal K X hx,Pi.basisFun_apply,Pi.single_apply]
  rw [cartan_action K X hx (Submodule.subset_span ⟨i,rfl⟩) t ht,he]

omit hx in
private theorem neg_action_aux (m : Mat K X r) (h : m ∈ cartanSpan K X r)
    (t : Tag r) {c : K} (he : ⁅m,vec K X t⁆ = c • vec K X t) :
    ⁅m,(vec K X t)ᵀ⁆ = -c • (vec K X t)ᵀ := by
  have hl := congrArg Matrix.transpose he
  rw [LieRing.of_associative_ring_bracket,transpose_sub,transpose_mul,transpose_mul,
    cartan_transpose h,transpose_smul] at hl
  rw [LieRing.of_associative_ring_bracket,neg_smul,← hl,neg_sub]

theorem action_neg (i : Fin r) (t : Tag r) (ht : Valid X t) :
    ⁅diagonal K X r i,(vec K X t)ᵀ⁆ =
      -root K X t (Pi.basisFun K (Fin r) i) • (vec K X t)ᵀ :=
  neg_action_aux K X _ (Submodule.subset_span ⟨i,rfl⟩) t (action K X hx i t ht)

theorem hm_action (z : H K r) (t : Tag r) (ht : Valid X t) :
    ⁅hm K X z,vec K X t⁆ = root K X t (readVec K z) • vec K X t := by
  simp only [cartan_action K X hx (hm_mem K X z) t ht,diagCoord_hm K X hx]
  rfl

theorem hm_action_neg (z : H K r) (t : Tag r) (ht : Valid X t) :
    ⁅hm K X z,(vec K X t)ᵀ⁆ = -root K X t (readVec K z) • (vec K X t)ᵀ :=
  neg_action_aux K X _ (hm_mem K X z) t (hm_action K X hx z t ht)

end Seaweed.Standard.Fold
