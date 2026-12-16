import IndexOne.AProjectionRoots

/-!
# Independence and exact cardinality of the four literal cascades

A list of blocks contributes at most one root per mirrored pair. The
classical tails add at most one root per occupied coordinate. In each
case the attained incidence rank forces equality and independence.
-/
namespace Seaweed.Classical
open Cascade RootBits Module
noncomputable section

private def Bound {α : Type} (s : Set α) (n : ℕ) :=
  ∃ t : Finset α, s ⊆ ↑t ∧ t.card ≤ n

variable {α : Type} {s t : Set α} {n m : ℕ}

private theorem Bound.empty : Bound (∅ : Set α) 0 :=
  ⟨∅, Set.empty_subset _, by simp⟩

private theorem Bound.add (hs : Bound s n) (ht : Bound t m) : Bound (s ∪ t) (n+m) := by
  classical
  obtain ⟨a, ha, ca⟩ := hs
  obtain ⟨b, hb, cb⟩ := ht
  exact ⟨a ∪ b, by rw [Finset.coe_union]; exact Set.union_subset_union ha hb,
    (Finset.card_union_le _ _).trans (Nat.add_le_add ca cb)⟩

private theorem Bound.ins (a : α) (hs : Bound s n) : Bound (insert a s) (n+1) := by
  classical
  obtain ⟨t, ht, ct⟩ := hs
  exact ⟨insert a t, by rw [Finset.coe_insert]; exact Set.insert_subset_insert ht,
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ct _)⟩

private theorem Bound.enum (f : ℕ → α) (h : ∀ a ∈ s, ∃ i < n, f i = a) : Bound s n := by
  classical
  refine ⟨(Finset.range n).image f, ?_, Finset.card_image_le.trans (by simp)⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := h a ha
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩

private theorem Bound.arcs_image {r : ℕ} [Zero α] (f : Atom (Fin r) → α) (d n k : ℕ)
    (b : Bool) : Bound (f '' arcs r d n k b) k := by
  apply Bound.enum (fun i =>
    if hi : d+i < r then
      if hj : d+n-1-i < r then f (edge b ⟨d+i,hi⟩ ⟨d+n-1-i,hj⟩)
      else 0
    else 0)
  rintro _ ⟨_,⟨i,j,hi,hk,hij,rfl⟩,rfl⟩
  refine ⟨i.val-d,by omega,?_⟩
  have hj : d+n-1-(i.val-d) = j.val := by omega
  simp [Nat.add_sub_of_le hi,hj,i.isLt,j.isLt]

private theorem Bound.row_image {r : ℕ} [Zero α] (f : Atom (Fin r) → α) (d : ℕ)
    (xs : List ℕ) (b : Bool) : Bound (f '' rowAt r d xs 0 b) (Cert.edges xs) := by
  induction xs generalizing d with
  | nil =>
    have h : pins r d 0 = ∅ := by
      ext e
      exact ⟨by rintro ⟨i,h,h',rfl⟩; omega, fun h => h.elim⟩
    rw [rowAt,h,Set.image_empty]
    exact Bound.empty
  | cons n xs ih =>
    rw [rowAt,Set.image_union]
    exact (Bound.arcs_image f d n (n/2) b).add (ih _)

variable (K : Type) [Field K] {r : ℕ}

private theorem Bound.pairs (d p : ℕ) : Bound (paired K r d p) p := by
  match p with
  | 0 => rw [paired]; exact Bound.empty
  | 1 => rw [paired]; simpa using Bound.empty.ins (coord K r d)
  | p+2 =>
    rw [paired]
    exact ((Bound.pairs (d+2) p).ins _).ins _

private theorem Bound.doubles (d p : ℕ) : Bound (doubled K r d p) p := by
  apply Bound.enum (fun i => (2 : K) • coord K r (d+i))
  rintro _ ⟨i, hlo, hhi, rfl⟩
  exact ⟨i-d, by omega, by rw [Nat.add_sub_of_le hlo]⟩

/-- The list count is exact, and these roots are a basis of their span. -/
def CascadeBasis (s : Set (RootSpace K r)) (n : ℕ) : Prop :=
  s.Finite ∧ s.ncard = n ∧ LinearIndependent K ((↑) : s → RootSpace K r)

private theorem Bound.exact_rank {s : Set (RootSpace K r)} (h : Bound s n)
    (hr : finrank K (Submodule.span K s) = n) : CascadeBasis K s n := by
  classical
  obtain ⟨t,ht,hc⟩ := h
  have hf := t.finite_toSet.subset ht
  letI : Fintype s := hf.fintype
  have hu : Fintype.card s ≤ n := by
    rw [← Set.toFinset_card]
    exact (Finset.card_le_card (Set.toFinset_subset.mpr ht)).trans hc
  have hl := finrank_span_le_card (R:=K) s
  rw [Set.toFinset_card,hr] at hl
  refine ⟨hf, ?_, ?_⟩
  · rw [Set.ncard,← Set.coe_fintypeCard,ENat.toNat_coe]
    exact le_antisymm hu hl
  · rw [linearIndependent_iff_card_eq_finrank_span,Subtype.range_coe]
    exact (le_antisymm hu hl).trans hr.symm

theorem basisA (r : ℕ) (a : Composition (r+1)) :
    CascadeBasis K (rootsA K r a) (Cert.edges (blocks (List.ofFn a ++ [true]))) := by
  let f : Atom (Fin (r+1)) → RootSpace K r
    | .same i j => coord K r i.val - coord K r j.val
    | _ => 0
  have hs : rootsA K r a = f '' CascadeA.row a := by
    ext x
    constructor
    · rintro ⟨i,j,hij,rfl⟩
      exact ⟨.same i j,hij,rfl⟩
    · rintro ⟨e,he,rfl⟩
      obtain ⟨i,j,rfl⟩ := CascadeA.pure_row a e he
      exact ⟨i,j,he,rfl⟩
  apply Bound.exact_rank
  · rw [hs]
    exact Bound.row_image f 0 _ false
  · change finrank K (spanA K r a) = _
    rw [spanA_eq]
    change rk K (CascadeA.projected r a) = _
    rw [CascadeA.projected_rank,CascadeA.row,incidence_rk K _ (by simp [blocks_last]),Nat.add_zero]

variable [NeZero (2 : K)]

theorem basisB (r : ℕ) (a : Composition (r+1)) :
    let xs := blocks (List.ofFn a)
    CascadeBasis K (rootsB K r a) (Cert.edges xs + (r - xs.sum)) := by
  apply Bound.exact_rank
  · exact (Bound.row_image (Atom.form K) 0 _ false).add (Bound.pairs K _ _)
  · change finrank K (spanB K r a) = _
    rw [spanB_eq]
    have h := blocks_le (List.ofFn a)
    rw [List.length_ofFn] at h
    exact incidence_rk K false (by omega)

theorem basisC (r : ℕ) (a : Composition (r+1)) :
    let xs := blocks (List.ofFn a)
    CascadeBasis K (rootsC K r a) (Cert.edges xs + (r - xs.sum)) := by
  apply Bound.exact_rank
  · exact (Bound.row_image (Atom.form K) 0 _ false).add (Bound.doubles K _ _)
  · change finrank K (spanC K r a) = _
    rw [spanC_eq]
    have h := blocks_le (List.ofFn a)
    rw [List.length_ofFn] at h
    exact incidence_rk K false (by omega)

theorem basisD (r : ℕ) (a : Composition (r+1)) :
    let xs := blocks (dCuts (List.ofFn a))
    let t := r - xs.sum
    CascadeBasis K (rootsD K r a) (Cert.edges xs + (t - t % 2)) := by
  apply Bound.exact_rank
  · exact (Bound.row_image (Atom.form K) 0 _ _).add (Bound.pairs K _ _)
  · change finrank K (spanD K r a) = _
    rw [spanD_eq]
    have hl : (dCuts (List.ofFn a)).length = r := by
      unfold dCuts
      split
      · rename_i b c v h
        have := congrArg List.length h
        simp at this ⊢
        omega
      · simp
    have h := blocks_le (dCuts (List.ofFn a))
    rw [hl] at h
    exact incidence_rk K (dSign (List.ofFn a)) (by omega)

end
end Seaweed.Classical
