import IndexOne.BCDLayerBase
import IndexOne.BCDLiteral

/-!
# Assembling the ordinary intervals and the classical tail

A completed interval has both endpoints strictly before the tail.
A root in the tail has every endpoint in the tail. Thus each half is
invisible to the other half's coroot tests, independently of the order
or the final sign switch.
-/
namespace Seaweed.Standard.Fold
open Family
variable {r : ℕ}

private theorem block_hi {xs : List ℕ} {d i j : ℕ}
    (h : Block xs d i j) : j < d + xs.sum := by
  induction xs generalizing d with
  | nil => exact (show False from h).elim
  | cons n ns ih =>
    rw [Block] at h
    rw [List.sum_cons]
    rcases h with h|h
    · omega
    · have := ih h
      omega

private theorem basic_of_arc {xs : List ℕ} {s : Bool} {d : ℕ} {t : Tag r}
    (h : basic (Arc xs d) s t) : basic (Block xs d) s t := by
  obtain ⟨i,j,hij,ha,ht⟩ := h
  refine ⟨i,j,hij,?_,ht⟩
  induction xs generalizing d with
  | nil => exact ha
  | cons n ns ih =>
    rw [Arc] at ha
    rw [Block]
    rcases ha with h|h
    · left; omega
    · exact .inr (ih h)

private theorem tail_of_mid {X : Family} {d : ℕ} {t : Tag r} (h : tailMid X d t) :
    Valid X t ∧ d ≤ start t := by
  cases t with
  | tip i =>
    rw [tailMid] at h
    exact ⟨h.2.elim Or.inr (fun e => .inl e.1),h.1⟩
  | diff i j | plus i j =>
    rw [tailMid] at h
    exact ⟨Fin.lt_iff_val_lt_val.mpr (by omega),h.2.1⟩

private theorem basic_lt {xs : List ℕ} {s : Bool} {t : Tag r}
    (h : basic (Block xs 0) s t) : start t < xs.sum := by
  obtain ⟨i,j,hij,hb,rfl⟩ := h
  have hu := block_hi hb
  rw [Fin.lt_iff_val_lt_val] at hij
  unfold ordinary
  split <;> rw [start] <;> omega

private theorem mixed_hit (X : Family) {xs : List ℕ} {s : Bool} {t u : Tag r}
    (ht : basic (Block xs 0) s t) (hu : Valid X u ∧ xs.sum ≤ start u) :
    hit X t u = 0 ∧ hit X u t = 0 := by
  obtain ⟨i,j,hij,hb,rfl⟩ := ht
  have hj : j.val < xs.sum := by simpa using block_hi hb
  have hi := lt_trans (Fin.lt_iff_val_lt_val.mp hij) hj
  have h0 (k : Fin r) (hk : xs.sum ≤ k.val) : i ≠ k ∧ j ≠ k :=
    ⟨(Fin.lt_iff_val_lt_val.mpr (lt_of_lt_of_le hi hk)).ne,
      (Fin.lt_iff_val_lt_val.mpr (lt_of_lt_of_le hj hk)).ne⟩
  cases u with
  | tip k =>
    obtain ⟨h₁,h₂⟩ := h0 k hu.2
    unfold ordinary
    split <;> simp [hit,evalZ,valAt,h₁,h₂,Ne.symm h₁,Ne.symm h₂]
  | diff k l | plus k l =>
    have hkl : k < l := hu.1
    obtain ⟨h₁,h₂⟩ := h0 k hu.2
    obtain ⟨h₃,h₄⟩ := h0 l (le_trans hu.2 (Fin.lt_iff_val_lt_val.mp hkl).le)
    unfold ordinary
    split <;> simp [hit,evalZ,valAt,h₁,h₂,h₃,h₄,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃,Ne.symm h₄]

theorem orthogonal_union (X : Family) (a : Row r)
    (hA : Orthogonal (r := r) X (basic (Arc (chunks X a) 0) (twist X a)))
    (hT : Orthogonal (r := r) X (tailMid X (chunks X a).sum)) : Orthogonal X (Center X a) := by
  rintro t c (ht|ht) (hc|hc) hn
  · exact hA _ _ ht hc hn
  · exact (mixed_hit X (basic_of_arc ht) (tail_of_mid hc)).1
  · exact (mixed_hit X (basic_of_arc hc) (tail_of_mid ht)).2
  · exact hT _ _ ht hc hn

theorem pieces_union (K : Type) [Field K] (X : Family) (a : Row r)
    (hA : Pieces (r := r) K X (basic (Block (chunks X a) 0) (twist X a))
      (basic (Arc (chunks X a) 0) (twist X a)))
    (hT : Pieces K X (fun t : Tag r => Valid X t ∧ (chunks X a).sum ≤ start t)
      (tailMid X (chunks X a).sum)) :
    Pieces K X (InRow X a) (Center X a) := by
  rintro t (ht|ht) hn
  · obtain ⟨u,c,hu,hnu,hc,h₁,h₂,b₁,b₂,he,hb⟩ := hA t ht (fun h => hn (.inl h))
    refine ⟨u,c,.inl hu,?_,.inl hc,h₁,h₂,?_,?_,he,hb⟩
    · exact fun h => h.elim hnu (fun hm =>
        (not_le_of_gt (basic_lt hu)) (tail_of_mid hm).2)
    · rintro d (hd|hd) hl hne
      · exact b₁ d hd hl hne
      · exact (mixed_hit X ht (tail_of_mid hd)).1
    · rintro d (hd|hd) hl hne
      · exact b₂ d hd hl hne
      · exact (mixed_hit X hu (tail_of_mid hd)).1
  · obtain ⟨u,c,hu,hnu,hc,h₁,h₂,b₁,b₂,he,hb⟩ := hT t ht (fun h => hn (.inr h))
    refine ⟨u,c,.inr hu,?_,.inr hc,h₁,h₂,?_,?_,he,hb⟩
    · exact fun h => h.elim (fun hm =>
        (not_le_of_gt (basic_lt (basic_of_arc hm))) hu.2) hnu
    · rintro d (hd|hd) hl hne
      · exact (mixed_hit X (basic_of_arc hd) ht).2
      · exact b₁ d hd hl hne
    · rintro d (hd|hd) hl hne
      · exact (mixed_hit X (basic_of_arc hd) hu).2
      · exact b₂ d hd hl hne

end Seaweed.Standard.Fold
