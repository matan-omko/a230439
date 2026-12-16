import IndexOne.CascadeRank
import IndexOne.JRBridge
import IndexOne.MaskBridge
import IndexOne.PinForest

/-!
# The type A rank formula on arbitrary omitted-root sets

In dimension r+1 all reversal equations annihilate the constant vector.
Pinning its first coordinate removes that single redundant dimension.
The unpinned index is one precisely for a single orbit.
-/

noncomputable section
namespace Seaweed.CascadeA
open Cascade RootBits JR Cert
variable {r : ℕ}

/-- The type A cascade of differences for one omitted-root indicator. -/
def row (a : Composition (r+1)) : Row (Fin (r+1)) :=
  incidence (r+1) (blocks (List.ofFn a ++ [true])) 0 false

/-- Fix the constant direction once, on the first side only. -/
def anchored (a : Composition (r+1)) : Row (Fin (r+1)) :=
  insert (.pin 0) (row a)

private theorem size (a : Composition (r+1)) :
    (blocks (List.ofFn a ++ [true])).sum = r+1 := by
  rw [blocks_sum,List.length_ofFn,Nat.add_sub_cancel]

theorem valid_row {C : Type} [AddCommGroup C] (a : Composition (r+1)) (f : Fin (r+1) → C) :
    Valid (row a) f ↔ ∀ i, f (MaskBridge.row a i) = f i := by
  rw [row, valid_iff_flat (by rw [size,Nat.add_zero]), switched_false, flat_blocks]
  have hl : (List.ofFn a).length = r := by simp
  rw [hl]
  constructor
  · rintro ⟨h,_⟩ i
    rw [← pad_fin f (MaskBridge.row a i), ← pad_fin f i]
    exact h _ (Nat.le_of_lt_succ i.isLt)
  · intro h
    refine ⟨?_,fun i h₁ h₂ => by omega⟩
    intro i hi
    let j : Fin (r+1) := ⟨i,by omega⟩
    exact (pad_fin f (MaskBridge.row a j)).trans ((h j).trans (pad_fin f j).symm)

private theorem odd_parts (b : Bool) (w : Word) (d : ℕ) (p : Bool)
    (hp : (if p then 1 else 0) = (d+1)%2) :
    oddRow b p w = odds (TypeC.parts b d (w ++ [some b])) := by
  induction w generalizing d p with
  | nil => simp [oddRow,TypeC.parts,odds,hp]
  | cons a w ih =>
    rw [List.cons_append,oddRow,TypeC.parts]
    split
    · rw [ih 0 true rfl,hp]
      simp [odds]
    · apply ih
      cases p <;> simp at hp ⊢ <;> omega

theorem num_fixed (a : Composition (r+1)) :
    Nat.card {i // MaskBridge.row a i = i} = odds (blocks (List.ofFn a ++ [true])) := by
  rw [blocks_complete]
  change _ = odds (TypeC.parts true 0 (bitWord (List.ofFn a) ++ [some true]))
  rw [← odd_parts true _ 0 true rfl, ← flip_card]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [Fin.ext_iff, flipAt, MaskBridge.row, reverse_bit]
  let F (i : ℕ) : ℕ := if revAt true (bitWord (List.ofFn a)) i = i then 1 else 0
  change (∑ i : Fin (r+1), F i.val) = ∑ i : Fin ((bitWord (List.ofFn a)).length+1), F i.val
  rw [Fin.sum_univ_eq_sum_range F, Fin.sum_univ_eq_sum_range F]
  have he : (bitWord (List.ofFn a)).length+1 = r+1 := by simp [bitWord]
  rw [he]

variable (K : Type) [Field K]

theorem rank_fixed (a : Composition (r+1)) :
    2 * rk K (row a) + Nat.card {i // MaskBridge.row a i = i} = r+1 := by
  rw [num_fixed,row,incidence_rk K _ (by rw [size,Nat.add_zero]),Nat.add_zero,
      edges_odds,size]

theorem rank_anchor (a : Composition (r+1)) :
    rk K (anchored a) = rk K (row a) + 1 :=
  rk_pin K (x := fun _ => 1) ((valid_row a _).mpr fun _ => rfl) one_ne_zero

private theorem pinned_iff (a b : Composition (r+1)) :
    (∀ f : Fin (r+1) → K, Valid (anchored a) f → Valid (row b) f → f = 0) ↔
    (∀ f : Fin (r+1) → Bool, (∀ i, f (MaskBridge.row a i) = f i) →
      (∀ i, f (MaskBridge.row b i) = f i) → ∀ i j, f i = f j) := by
  classical
  constructor
  · intro h f ha hb i j
    let g (x : Fin (r+1)) : K := if f x = f 0 then 0 else 1
    have h₁ : Valid (anchored a) g :=
      valid_pin.mpr ⟨by simp [g],(valid_row a g).mpr fun x => by simp [g,ha x]⟩
    have h₂ : Valid (row b) g := (valid_row b g).mpr fun x => by simp [g,hb x]
    have hg (x : Fin (r+1)) : f x = f 0 := by
      simpa [g] using congrFun (h g h₁ h₂) x
    exact (hg i).trans (hg j).symm
  · intro h f ha hb
    obtain ⟨h₀,h₁⟩ := valid_pin.mp ha
    have hf := (valid_row a f).mp h₁
    have hg := (valid_row b f).mp hb
    funext i
    simpa [h₀] using h (fun x => decide (f x = 0))
      (fun x => by simp [hf]) (fun x => by simp [hg]) i 0

/-- The direct bridge from the two independent cascades in type A to
the original orbit problem. The two sides may have common cuts. -/
theorem compl_iff_indexOne (a b : Composition (r+1)) :
    IsCompl (span K (anchored a)) (span K (row b)) ↔ IndexOne (n := r+1) a b := by
  rw [compl_iff, pinned_iff K, rank_anchor K, MaskBridge.orbit,
      orbit_iff _ _ (MaskBridge.row_involutive a) (MaskBridge.row_involutive b)]
  have ha := rank_fixed K a
  have hb := rank_fixed K b
  apply and_congr_right
  intro _
  omega

/-- On the full ambient space the central scalar always contributes one. -/
theorem idx_one (a b : Composition (r+1)) :
    idx K (row (r := r)) a b = 1 ↔ IndexOne (n := r+1) a b := by
  have h := rank_bounds K (row (r := r)) a b
  have h₀ : Valid (row a ∪ row b) (fun _ => (1 : K)) :=
    valid_union.mpr ⟨(valid_row a _).mpr fun _ => rfl,(valid_row b _).mpr fun _ => rfl⟩
  have hu : rk K (anchored a ∪ row b) = jointRank K row a b + 1 := by
    rw [anchored,Set.insert_union,jointRank]
    exact rk_pin K h₀ one_ne_zero
  have hv := rk_le K (anchored a ∪ row b)
  rw [hu,Fintype.card_fin] at hv
  have he : (∀ w : Fin (r+1) → K, Valid (anchored a) w → Valid (row b) w → w = 0) ↔
      rk K (anchored a ∪ row b) = r+1 := by
    rw [← full_iff K]
    simp only [valid_union,and_imp]
  rw [← compl_iff_indexOne K,compl_iff, he,hu,rank_anchor K,idx,Profile.indexValue,Fintype.card_fin]
  simp only [Function.comp_apply] at h ⊢
  omega

end Seaweed.CascadeA
