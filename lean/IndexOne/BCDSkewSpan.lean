import IndexOne.BCDSkewVec

/-! # The skew projection of each matrix unit belongs to the classical root span -/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix
variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}

def ambient (r : ℕ) : Submodule K (Mat K X r) :=
  Submodule.span K (Set.range (basisVec K X (r := r) (fun _ => false,fun _ => false)))

private theorem pos_full (t : Tag r) : On X (fun _ => false) t := by
  cases t <;> simp [On,path]

private theorem mem_diag (i : Fin r) :
    Standard.diagonal K X r i ∈ ambient K X r :=
  Submodule.subset_span ⟨.inl i,rfl⟩

private theorem mem_vec (t : Tag r) (ht : Valid X t) : vec K X t ∈ ambient K X r :=
  Submodule.subset_span ⟨.inr (.inl ⟨t,ht,pos_full X t⟩),rfl⟩

theorem ambient_transpose (m : Mat K X r) (h : m ∈ ambient K X r) :
    mᵀ ∈ ambient K X r := by
  unfold ambient at h
  induction h using Submodule.span_induction with
  | mem m h =>
    rcases h with ⟨i|i|i,rfl⟩
    · change (Standard.diagonal K X r i)ᵀ ∈ _
      simp only [Standard.diagonal,transpose_sub,unit_transpose]
      exact mem_diag K X i
    · exact Submodule.subset_span ⟨.inr (.inr i),rfl⟩
    · change ((vec K X i.val)ᵀ)ᵀ ∈ _
      rw [transpose_transpose]
      exact mem_vec K X _ i.property.1
  | zero => rw [transpose_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hu hv => rw [transpose_add]; exact Submodule.add_mem _ hu hv
  | smul c _ _ hu => rw [transpose_smul]; exact Submodule.smul_mem _ c hu

private theorem sk_mem_flip (i j : Point X r)
    (h : sk K X (unit K X r i j) ∈ ambient K X r) :
    sk K X (unit K X r j i) ∈ ambient K X r := by
  have hh := ambient_transpose K X _ h
  rwa [sk,transpose_sub,← adj_transpose,unit_transpose] at hh

private theorem sk_mem_rev (i j : Point X r)
    (h : sk K X (unit K X r j.rev i.rev) ∈ ambient K X r) :
    sk K X (unit K X r i j) ∈ ambient K X r := by
  have he : sk K X (adj K X r (unit K X r i j)) ∈ ambient K X r := by
    rw [adj_unit,sk,map_smul,← smul_sub]
    exact Submodule.smul_mem _ _ h
  rw [sk,adj_adj,← neg_sub] at he
  exact (Submodule.neg_mem_iff _).mp he

include hx
private theorem sk_mem_tt (i j : Fin r) :
    sk K X (unit K X r i j) ∈ ambient K X r := by
  rcases lt_trichotomy i j with h|h|h
  · rw [sk_top_top K X hx]
    exact mem_vec K X (.diff i j) h
  · subst j
    rw [sk_top_top K X hx]
    simpa only [Standard.diagonal,if_neg hx] using mem_diag K X i
  · apply sk_mem_flip K X (r := r) ⟨j,fit X hx j⟩ ⟨i,fit X hx i⟩
    change sk K X (unit K X r j i) ∈ _
    rw [sk_top_top K X hx]
    exact mem_vec K X (.diff j i) h

private theorem sk_mem_tb (i j : Fin r) :
    sk K X (unit K X r i (mirror X r j)) ∈ ambient K X r := by
  rw [sk_top_bot K X hx]
  rcases lt_trichotomy i j with h|h|h
  · exact mem_vec K X (.plus i j) h
  · subst j
    split
    · rename_i hC
      subst X
      have h := mem_vec K .C (.tip i) (Or.inr rfl)
      simp only [vec,if_pos rfl] at h
      exact Submodule.add_mem _ h h
    · rw [sub_self]
      exact Submodule.zero_mem _
  · have hm := mem_vec K X (.plus j i) h
    rw [vec] at hm
    split
    · rename_i hC
      rw [if_pos hC,add_comm] at hm
      exact hm
    · rename_i hC
      rw [if_neg hC] at hm
      rw [← neg_sub]
      exact Submodule.neg_mem _ hm

private theorem sk_mem_left (i j : Point X r) (h : i.val < r) :
    sk K X (unit K X r i j) ∈ ambient K X r := by
  let u : Fin r := ⟨i.val,h⟩
  by_cases h₁ : j.val < r
  · exact sk_mem_tt K X hx u ⟨j.val,h₁⟩
  by_cases h₂ : j.rev.val < r
  · have he : j.val = mirror X r j.rev.val := by rw [mirror_rev,Fin.rev_rev]
    rw [he]
    exact sk_mem_tb K X hx u ⟨j.rev.val,h₂⟩
  have hh : X = .B ∧ j.val = r := by
    have hj := j.isLt
    cases X <;> simp only [Fin.val_rev,size] at * <;> first | contradiction | exact ⟨trivial,by omega⟩ | exfalso; omega
  obtain ⟨rfl,hj⟩ := hh
  rw [hj]
  change sk K .B (unit K .B r u r) ∈ _
  rw [sk_top_mid]
  exact mem_vec K .B _ (Or.inl rfl)

private theorem sk_mem_upper (i j : Point X r) (h : i.val ≤ j.val) :
    sk K X (unit K X r i j) ∈ ambient K X r := by
  by_cases hi : i.val < r
  · exact sk_mem_left K X hx i j hi
  by_cases hj : j.rev.val < r
  · exact sk_mem_rev K X i j (sk_mem_left K X hx _ _ hj)
  have hh : X = .B ∧ i.val = r ∧ j.val = r := by
    have hu := j.isLt
    cases X <;> simp only [Fin.val_rev,size] at * <;> first | contradiction | exact ⟨trivial,by omega⟩ | exfalso; omega
  obtain ⟨rfl,h₁,h₂⟩ := hh
  rw [sk_unit,h₁,h₂]
  simp only [eps,show Family.B ≠ .C by decide,false_and,if_false,one_mul,one_smul,
    show mirror .B r r = r by simp only [mirror,size]; omega,sub_self]
  exact Submodule.zero_mem _

theorem sk_mem_unit (i j : Point X r) :
    sk K X (unit K X r i j) ∈ ambient K X r := by
  rcases le_total i.val j.val with h|h
  · exact sk_mem_upper K X hx i j h
  · exact sk_mem_flip K X j i (sk_mem_upper K X hx j i h)

end Seaweed.Standard.Fold
