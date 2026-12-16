import IndexOne.BCDLayout

/-!
# The positive roots supported by a row

A completed block contains precisely those pairs joined across uncut
gaps and not belonging to the unfinished tail. The two last bits for
type D are sorted before applying this test. The order of these bits
specifies the sign of the last coordinate in the completed block.
-/
namespace Seaweed.Standard.Fold
open Family RootBits Seaweed.Classical

variable {r : ℕ}

theorem chunks_le (X : Family) (a : Row r) : (chunks X a).sum ≤ r := by
  have h (w : List Bool) : (dCuts w).length = w.length := by
    unfold dCuts
    cases e : w.reverse with
    | nil => rfl
    | cons b l =>
      cases l with
      | nil => rfl
      | cons c u =>
        have he := congrArg List.length e
        simp at he ⊢
        omega
  unfold chunks
  split <;> apply (blocks_le _).trans <;> simp [h]

theorem Block.bound {xs : List ℕ} {d i j : ℕ} (h : Block xs d i j) :
    d ≤ i ∧ j < d + xs.sum := by
  induction xs generalizing d with
  | nil => exact (show False from h).elim
  | cons n ns ih =>
    rw [Block] at h
    rw [List.sum_cons]
    rcases h with h|h
    · omega
    · have := ih h
      omega

private theorem block_snoc (xs : List ℕ) (d i j n : ℕ) :
    Block (xs ++ [n]) d i j ↔ Block xs d i j ∨ (d + xs.sum ≤ i ∧ j < d + xs.sum + n) := by
  induction xs generalizing d with
  | nil => simp [Block]
  | cons a xs ih =>
    rw [List.cons_append,Block,ih,List.sum_cons,Block,← Nat.add_assoc,or_assoc]

private theorem blocks_snoc (w : List Bool) :
    blocks (w ++ [true]) = blocks w ++ [w.length - (blocks w).sum + 1] := by
  simp only [blocks,bitWord,List.map_append,List.map_singleton,if_true,Cert.parts_append]
  simp [TypeC.parts]

private def gap (w : List Bool) (i j : ℕ) : Prop :=
  ∀ k : ℕ, i ≤ k → k < j → w[k]? ≠ some true

private theorem gap_snoc (w : List Bool) (b : Bool) (i j : ℕ) :
    gap (w ++ [b]) i j ↔ gap w i j ∧ (i ≤ w.length → w.length < j → b = false) := by
  constructor
  · intro h
    refine ⟨fun k hk hj => ?_,fun hi hj => ?_⟩
    · by_cases he : k < w.length
      · simpa only [List.getElem?_append_left he] using h k hk hj
      · simp [List.getElem?_eq_none (le_of_not_gt he)]
    · have he := h w.length hi hj
      simpa [List.getElem?_append_right] using he
  · rintro ⟨hg,hb⟩ k hi hj
    rcases lt_trichotomy k w.length with h|h|h
    · simpa only [List.getElem?_append_left h] using hg k hi hj
    · subst k
      simp [List.getElem?_append_right,hb hi hj]
    · simp [List.getElem?_eq_none (show (w ++ [b]).length ≤ k by simp;omega)]

private theorem gap_iff (w : List Bool) (i j : ℕ) :
    gap w i j ↔ Block (blocks w) 0 i j ∨ (blocks w).sum ≤ i := by
  induction w using List.reverseRecOn with
  | nil => simp [gap,blocks,bitWord,TypeC.parts]
  | append_singleton w b ih =>
    rw [gap_snoc,ih]
    cases b with
    | false => simp [blocks_blank]
    | true =>
      have h := blocks_le w
      have h' : Block (blocks w) 0 i j → j < (blocks w).sum :=
        fun hb => by simpa using hb.bound.2
      rw [blocks_last,blocks_snoc,block_snoc]
      simp only [Bool.true_eq_false]
      by_cases hB : Block (blocks w) 0 i j
      · have := h' hB
        simp only [hB,true_or,true_and]
        exact iff_true_intro (fun _ he => by omega)
      · rw [Nat.zero_add,← Nat.add_assoc,Nat.add_sub_of_le h]
        simp only [hB,false_or]
        constructor
        · rintro ⟨hb,hc⟩
          by_cases hw : i ≤ w.length
          · exact .inl ⟨hb,Nat.lt_succ_of_le (le_of_not_gt (hc hw))⟩
          · exact .inr (lt_of_not_ge hw)
        · rintro (⟨hb,hj⟩|hi)
          · exact ⟨hb,fun _ hc => by omega⟩
          · exact ⟨by omega,fun hw _ => by omega⟩

private theorem tail_iff (w : List Bool) (i : ℕ) :
    (blocks w).sum ≤ i ↔ gap w i w.length := by
  rw [gap_iff,or_iff_right]
  intro h
  have := h.bound
  have := blocks_le w
  omega

private theorem path_iff (a : Row r) (i j : ℕ) :
    path a i j ↔ gap (List.ofFn a) i j := by
  constructor
  · intro h k hi hj
    by_cases hk : k < r
    · simp [List.getElem?_ofFn,h ⟨k,hk⟩ hi hj,hk]
    · simp [List.getElem?_ofFn,hk]
  · intro h k hi hj
    simpa [List.getElem?_ofFn,k.isLt] using h k.val hi hj


private theorem basic_diff (P : ℕ → ℕ → Prop) (s : Bool) (i j : Fin r) :
    basic P s (.diff i j) ↔ i < j ∧ P i.val j.val ∧ ¬(s = true ∧ j.val+1=r) := by
  constructor
  · rintro ⟨k,l,hk,hp,he⟩
    unfold ordinary at he
    split at he
    · contradiction
    · rename_i h
      cases he
      exact ⟨hk,hp,h⟩
  · rintro ⟨hij,hp,hj⟩
    exact ⟨i,j,hij,hp,(if_neg hj).symm⟩

private theorem basic_plus (P : ℕ → ℕ → Prop) (s : Bool) (i j : Fin r) :
    basic P s (.plus i j) ↔ i < j ∧ P i.val j.val ∧ (s = true ∧ j.val+1=r) := by
  constructor
  · rintro ⟨k,l,hk,hp,he⟩
    unfold ordinary at he
    split at he
    · rename_i h
      cases he
      exact ⟨hk,hp,h⟩
    · contradiction
  · rintro ⟨hij,hp,hj⟩
    exact ⟨i,j,hij,hp,(if_pos hj).symm⟩

private theorem basic_tip (P : ℕ → ℕ → Prop) (s : Bool) (i : Fin r) :
    ¬ basic P s (.tip i) := by
  rintro ⟨k,l,_,_,he⟩
  unfold ordinary at he
  split at he <;> contradiction

private theorem plain (X : Family) (h : X ≠ .D) (a : Row r) (t : Tag r) :
    InRow X a t ↔ Valid X t ∧ On X a t := by
  have ht (i : ℕ) : (blocks (List.ofFn a)).sum ≤ i ↔ path a i r := by
    rw [tail_iff,path_iff]
    simp
  cases t with
  | diff i j =>
    simp only [InRow,chunks,twist,if_neg h,basic_diff,start,Valid,On,
      Bool.false_eq_true,false_and,not_false_eq_true,and_true,path_iff,gap_iff,and_or_left]
  | plus i j =>
    simp [InRow,chunks,twist,h,basic_plus,start,Valid,On,ht]
  | tip i =>
    simp [InRow,chunks,twist,h,basic_tip,start,Valid,On,ht]


private theorem gap_pair (w : List Bool) (x y : Bool) (i j : ℕ) :
    gap (w ++ [x,y]) i j ↔ gap w i j ∧
      (i ≤ w.length → w.length < j → x = false) ∧
      (i ≤ w.length+1 → w.length+1 < j → y = false) := by
  rw [show w ++ [x,y] = w ++ [x] ++ [y] by simp,
    gap_snoc,gap_snoc,List.length_append,List.length_singleton,and_assoc]

private theorem gap_after (w : List Bool) (i j : ℕ) (h : w.length ≤ i) :
    gap w i j :=
  (gap_iff _ _ _).mpr (.inr ((blocks_le w).trans h))

private theorem gap_end (w : List Bool) (i j : ℕ) (h : w.length ≤ j) :
    gap w i j ↔ gap w i w.length := by
  rw [gap_iff,←tail_iff,or_iff_right]
  intro he
  have := he.bound
  have := blocks_le w
  omega

private theorem d_diff (w : List Bool) (x y : Bool) (hlen : r = w.length+2)
    (i j : Fin r) (hij : i < j) :
    (Block (blocks (w ++ [x && y,x || y])) 0 i.val j.val ∧
      ¬ ((x && !y) = true ∧ j.val+1=r)) ∨ (blocks (w ++ [x && y,x || y])).sum ≤ i.val ↔
      gap (w ++ [x,y]) i.val j.val := by
  cases x <;> cases y
  · simpa using (gap_iff (w ++ [false,false]) i.val j.val).symm
  · simpa using (gap_iff (w ++ [false,true]) i.val j.val).symm
  · have hi : i.val ≤ w.length := by omega
    have hj : ¬w.length+1 < j.val := by omega
    have ht : ¬ (blocks (w ++ [false,true])).sum ≤ i.val := by rw [blocks_full]; omega
    change (Block (blocks (w ++ [false,true])) 0 i.val j.val ∧ ¬(true = true ∧ _)) ∨
      (blocks (w ++ [false,true])).sum ≤ i.val ↔ _
    have he := gap_iff (w ++ [false,true]) i.val j.val
    rw [or_iff_left ht] at he
    rw [or_iff_left ht,←he,gap_pair,gap_pair]
    simp only [hj,false_implies,hi,true_implies,implies_true,and_true,true_and,
      Bool.true_eq_false, imp_false]
    rw [show j.val+1 = r ↔ w.length < j.val by omega]
    simp
  · simpa using (gap_iff (w ++ [true,true]) i.val j.val).symm

private theorem d_plus (w : List Bool) (x y : Bool) (hlen : r = w.length+2)
    (i j : Fin r) (hij : i < j) :
    (Block (blocks (w ++ [x && y,x || y])) 0 i.val j.val ∧
      ((x && !y) = true ∧ j.val+1=r)) ∨ (blocks (w ++ [x && y,x || y])).sum ≤ i.val ↔
      gap (w ++ [x,y]) i.val (r-2) ∧ gap (w ++ [x,y]) (r-1) r ∧
      (j.val+1=r ∨ gap (w ++ [x,y]) (r-2) (r-1)) := by
  have hi : i.val ≤ w.length := by omega
  have hj : ¬w.length+1 < j.val := by omega
  have hu : r - 2 = w.length := by omega
  have hv : r - 1 = w.length+1 := by omega
  rw [hu,hv]
  have hf : ¬(blocks (w ++ [false,true])).sum ≤ i.val := by rw [blocks_full]; omega
  have ht : ¬(blocks (w ++ [true,true])).sum ≤ i.val := by rw [blocks_full]; omega
  have he := gap_iff (w ++ [false,true]) i.val j.val
  rw [or_iff_left hf,gap_pair] at he
  simp only [hj,false_implies,implies_true,and_true] at he
  simp only [gap_pair, gap_after w _ _ (le_refl _), gap_after w _ _ (Nat.le_succ _),
    Nat.lt_succ_self, Nat.not_lt_zero, lt_self_iff_false, Nat.not_succ_le_self,
    show w.length + 1 < r by omega, show w.length + 1 ≤ w.length + 1 by omega,
    show ¬ w.length + 1 < w.length by omega, le_refl, false_implies,true_implies,
    implies_true,true_and,and_true]
  cases x <;> cases y <;> simp [hf, ht, ← he,blocks_short,tail_iff]
  by_cases e : j.val + 1 = r
  · simp [e,gap_end w _ j.val (by omega)]
  · simp [e]


/-- For each root tag, supported on the selected simple roots is equivalent
to lying in a completed interval with the given sign, or the final tail. -/
theorem inRow_iff (X : Family) (_hx : X ≠ .A) {r : ℕ} (hr : X.startsAt ≤ r)
    (a : Row r) (t : Tag r) : InRow X a t ↔ Valid X t ∧ On X a t := by
  by_cases h : X = .D
  · subst X
    have hl : (List.ofFn a).length = r := by simp
    have h₂ : 2 ≤ r := hr
    obtain ⟨w,x,y,he⟩ := ends_pair (u := List.ofFn a) (hl.symm ▸ h₂)
    have hlen : r = w.length + 2 := by rw [he,List.length_append] at hl; exact hl.symm
    cases t with
    | diff i j =>
      simp only [InRow,chunks,twist,if_true,basic_diff,start,Valid,On,path_iff,
        he,dCuts_last,dSign_last,← and_or_left]
      exact and_congr_right (d_diff w x y hlen i j)
    | plus i j =>
      simp only [InRow,chunks,twist,if_true,basic_plus,start,Valid,On,path_iff,
        he,dCuts_last,dSign_last,← and_or_left]
      exact and_congr_right (d_plus w x y hlen i j)
    | tip i => simp [InRow,basic_tip,Valid]
  · exact plain X h a t

end Seaweed.Standard.Fold
