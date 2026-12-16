import IndexOne.BCDStandardFlags
import IndexOne.BCDIsotropic

/-! # The two maximal isotropic coordinate spaces at the D fork -/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix

variable (K : Type) [Field K] (X : Family) {r : ℕ}

theorem standardFlag_isotropic (hx : X ≠ .A) (a : Row r) (op : Bool)
    (k : Fin r) (hk : flagCut X a k) {x y : Point X r → K}
    (h : x ∈ standardFlag K X a op k) (hy : y ∈ standardFlag K X a op k) :
    x ⬝ᵥ (formM K X r *ᵥ y) = 0 := by
  have hl := (height_drop X a k).2.mpr hk
  have ht : 0 < heightAt X a k.val :=
    lt_of_le_of_lt (by unfold heightAt; split <;> simp) hl
  cases op
  · rw [standardFlag_eq K X a false _ (height_index X hx a) k _ hl le_rfl] at h hy
    exact upper_flag_isotropic K X hx a _ ht h hy
  rw [standardFlag_eq K X a true (fun i => -lv X a i.val)
    (fun i => by simpa only [ite_true,lv_rev X hx] using height_index X hx a i.rev)
    k _ hl le_rfl] at h hy
  exact lower_flag_isotropic K X hx a _ ht h hy

/-- Away from the two D endpoints the chosen spaces are precisely the
ordinary initial blocks corresponding to the omitted nodes. -/
theorem flagCut_chain (a : Row r) (k : Fin r) (hk : X = .D → k.val+2 < r) :
    flagCut X a k ↔ a k = true := by
  rw [flagCut,if_neg (fun h => (not_le_of_gt (hk h.1)) h.2)]

theorem flagIndex_chain (a : Row r) (k : Fin r) (hk : X = .D → k.val+1 < r)
    (i : Point X r) : flagIndex X a i ≤ k.val ↔ i.val ≤ k.val := by
  unfold flagIndex
  split
  · rename_i h
    obtain ⟨rfl,_,he⟩ := h
    have := hk rfl
    simp only [Fin.val_rev,size]
    omega
  exact Iff.rfl

private theorem cuts_adj (a : Row r) (k : Fin r) :
    cuts a k.val (k.val+1) = if a k then 1 else 0 := by
  cases h : a k
  · rw [if_neg (by decide),cuts_zero]
    intro j hj hj'
    rwa [show j = k by ext; omega]
  have e : (Finset.univ.filter fun i : Fin r =>
      k.val ≤ i.val ∧ i.val < k.val+1 ∧ a i = true) = {k} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h => Fin.ext (by omega), by rintro rfl; exact ⟨le_rfl,by omega,h⟩⟩
  rw [cuts,e,Finset.card_singleton,if_pos rfl,Nat.cast_one]

private theorem fork_bits (a : Row r) (l u : Fin r) (hl : l.val+2 = r) (hu : u.val+1 = r) :
    cuts a (r-2) (r-1) = (if a l then 1 else 0) ∧
      cuts a (r-1) r = (if a u then 1 else 0) := by
  constructor
  · rw [← cuts_adj a l,show r-2 = l.val by omega,show r-1 = l.val+1 by omega]
  rw [← cuts_adj a u,show r-1 = u.val by omega,hu]

theorem flagCut_fork (a : Row r) (l u : Fin r) (hl : l.val+2 = r) (hu : u.val+1 = r) :
    (flagCut .D a l ↔ a l = true ∧ a u = true) ∧
      (flagCut .D a u ↔ a l ≠ a u) := by
  obtain ⟨el,eu⟩ := fork_bits a l u hl hu
  rw [flagCut,flagCut,if_pos ⟨rfl,hl.ge⟩,if_neg (show l.val+1 ≠ r by omega),if_pos ⟨rfl,by omega⟩,
    if_pos hu,el,eu]
  cases a l <;> cases a u <;> decide

/-- For the difference node alone, the final coordinate is replaced by
its mirror. For the sum node alone the ordinary first r coordinates remain. -/
theorem flagIndex_fork (a : Row r) (l u : Fin r) (hl : l.val+2 = r) (hu : u.val+1 = r)
    (i : Point .D r) :
    flagIndex .D a i ≤ u.val ↔
      if a l = true ∧ a u = false then i.val+1 < r ∨ i.val = r else i.val < r := by
  obtain ⟨el,eu⟩ := fork_bits a l u hl hu
  rw [flagIndex,el,eu]
  cases a l <;> cases a u <;> simp [Fin.val_rev,size] <;> first | omega | split_ifs <;> omega

end Seaweed.Standard.Fold
