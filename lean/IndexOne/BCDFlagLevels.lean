import IndexOne.BCDFlags
import IndexOne.BCDLevels

/-! # Signed order of isotropic coordinates

The fork of D has two choices of maximal isotropic subspace. When only
the difference node is omitted, exchange the last coordinate with its
reflected partner. With both nodes omitted, the largest selected space
has dimension r−1 instead. The descending absolute levels in this order
record each selected dimension as a strict drop.
-/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix

variable (K : Type) [Field K] (X : Family) {r : ℕ}

theorem upper_flag (hx : X ≠ .A) (a : Row r) (m : Mat K X r) :
    m ∈ upperParabolic K X a ↔
      mᵀ * formM K X r + formM K X r * m = 0 ∧
        Stabilizes K X (fun i => lv X a i.val) m :=
  mem_flag_stab K X _ (lv_rev X hx a) m

theorem lower_flag (hx : X ≠ .A) (a : Row r) (m : Mat K X r) :
    m ∈ lowerParabolic K X a ↔
      mᵀ * formM K X r + formM K X r * m = 0 ∧
        Stabilizes K X (fun i => -lv X a i.val) m :=
  mem_flag_stab K X (fun i => -lv X a i.val) (by intro i; simp only [lv_rev X hx]) m

/-- Interchange the middle pair precisely when the D difference node alone is omitted. -/
def flagIndex (a : Row r) (i : Point X r) : ℕ :=
  if X = .D ∧ cuts a (r-1) r < cuts a (r-2) (r-1) ∧ (i.val + 1 = r ∨ i.val = r)
    then i.rev.val else i.val

/-- A cut chooses the space of dimension k+1. At the D fork the two bits
together choose dimension r−1 and exactly one bit chooses dimension r. -/
def flagCut (a : Row r) (k : Fin r) : Prop :=
  if X = .D ∧ r ≤ k.val+2 then
    if k.val+1 = r then cuts a (r-1) r ≠ cuts a (r-2) (r-1)
    else 0 < cuts a (r-1) r ∧ 0 < cuts a (r-2) (r-1)
  else a k = true

def heightAt (a : Row r) (i : ℕ) : ℤ :=
  if i < r then |lv X a i| else 0

private theorem lv_nonneg (a : Row r) (i : ℕ) (hi : i < r) (hd : X = .D → i+1 < r) :
    0 ≤ lv X a i := by
  by_cases he : X = .D
  · subst X
    have h := hd rfl
    have h₁ := lv_diff .D a ⟨i,hi⟩ ⟨i+1,h⟩ (by simp)
    have h₂ := (lv_plus_D a ⟨i,hi⟩ ⟨i+1,h⟩ (by simp)).1
    have h₃ := cuts_nonneg a i (i+1)
    simp only at h₁ h₂
    omega
  rw [lv_first X a hi,level,if_neg he]
  have := cuts_nonneg a i r
  omega

theorem lv_D_final (a : Row r) (hr : 0 < r) :
    lv .D a (r-1) = cuts a (r-1) r - cuts a (r-2) (r-1) := by
  rw [lv_first .D a (by omega),level,if_pos rfl,cuts_self,mul_zero,zero_add]

theorem height_index (hx : X ≠ .A) (a : Row r) (i : Point X r) :
    heightAt X a (flagIndex X a i) = max (lv X a i.val) 0 := by
  by_cases hi : i.val < r
  · have h := i.isLt
    have hr : r ≤ i.rev.val := by cases X <;> simp [size,Fin.val_rev] at * <;> omega
    by_cases hd : X = .D ∧ i.val+1 = r
    · obtain ⟨rfl,he⟩ := hd
      have e : i.val = r-1 := by omega
      by_cases hq : cuts a (r-1) r < cuts a (r-2) (r-1)
      · rw [flagIndex,if_pos ⟨rfl,hq,.inl he⟩,heightAt,if_neg (not_lt.mpr hr),
          e,lv_D_final a (by omega),max_eq_right (by omega)]
      rw [flagIndex,if_neg (by tauto),heightAt,if_pos hi,e,lv_D_final a (by omega),
        abs_of_nonneg (by omega),max_eq_left (by omega)]
    have hn := lv_nonneg X a i.val hi (by intro h; by_contra h'; exact hd ⟨h,by omega⟩)
    rw [flagIndex,if_neg (by rintro ⟨h,_,h'⟩; exact hd ⟨h,by omega⟩),heightAt,if_pos hi,
      abs_of_nonneg hn,max_eq_left hn]
  by_cases hj : i.rev.val < r
  · rw [show lv X a i.val = -lv X a i.rev.val by rw [lv_rev X hx,neg_neg]]
    by_cases hd : X = .D ∧ i.rev.val+1 = r
    · obtain ⟨rfl,he⟩ := hd
      have e : i.rev.val = r-1 := by omega
      have ei : i.val = r := by have h := i.isLt; simp only [Fin.val_rev,size] at he h; omega
      by_cases hq : cuts a (r-1) r < cuts a (r-2) (r-1)
      · rw [flagIndex,if_pos ⟨rfl,hq,.inr ei⟩,heightAt,if_pos hj,e,
          lv_D_final a (by omega),abs_of_neg (by omega),max_eq_left (by omega)]
      rw [flagIndex,if_neg (by tauto),heightAt,if_neg hi,e,lv_D_final a (by omega),
        max_eq_right (by omega)]
    have hn := lv_nonneg X a i.rev.val hj (by intro h; exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hj) (fun e => hd ⟨h,e⟩))
    have h : ¬ (X = .D ∧ cuts a (r-1) r < cuts a (r-2) (r-1) ∧
        (i.val+1 = r ∨ i.val = r)) := by
      rintro ⟨rfl,_,he⟩
      apply hd
      exact ⟨rfl, by simp only [Fin.val_rev,size] at *; omega⟩
    rw [flagIndex,if_neg h,heightAt,if_neg hi,max_eq_right (by omega)]
  have hb : X = .B ∧ i.val = r := by
    have h := i.isLt
    cases X <;> simp [size,Fin.val_rev] at * <;> omega
  obtain ⟨rfl,e⟩ := hb
  simp [flagIndex,heightAt,hi,e,lv_middle]

theorem cuts_adj_pos (a : Row r) (k : Fin r) :
    0 < cuts a k.val (k.val+1) ↔ a k = true := by
  have h : cuts a k.val (k.val+1) = 0 ↔ a k = false := by
    rw [cuts_zero]
    refine ⟨fun g => g k le_rfl (by omega),fun g j hj hj' => ?_⟩
    rwa [show j = k by ext; omega]
  have := cuts_nonneg a k.val (k.val+1)
  cases he : a k <;> simp [he] at h ⊢ <;> omega

theorem height_drop (a : Row r) (k : Fin r) :
    heightAt X a (k.val+1) ≤ heightAt X a k.val ∧
      (heightAt X a (k.val+1) < heightAt X a k.val ↔ flagCut X a k) := by
  by_cases hd : X = .D ∧ r ≤ k.val+2
  · rw [flagCut,if_pos hd]
    obtain ⟨rfl,hk⟩ := hd
    by_cases he : k.val+1 = r
    · rw [if_pos he,heightAt,heightAt,if_neg (by omega),if_pos k.isLt,
        show k.val = r-1 by omega,lv_D_final a (by omega)]
      exact ⟨abs_nonneg _,abs_pos.trans sub_ne_zero⟩
    rw [if_neg he,heightAt,heightAt,if_pos (show k.val+1 < r by omega),if_pos k.isLt,
      show k.val+1 = r-1 by omega,lv_D_final a (by omega),
      show k.val = r-2 by omega,lv_first .D a (by omega),level,if_pos rfl]
    have hp := cuts_nonneg a (r-2) (r-1)
    have hq := cuts_nonneg a (r-1) r
    rw [abs_of_nonneg (show 0 ≤ 2 * cuts a (r-2) (r-1) + cuts a (r-1) r -
        cuts a (r-2) (r-1) by omega)]
    rcases le_total (cuts a (r-2) (r-1)) (cuts a (r-1) r) with h|h
    · rw [abs_of_nonneg (by omega)]
      omega
    rw [abs_of_nonpos (by omega)]
    omega
  have hk := lv_nonneg X a k.val k.isLt (by intro he; by_contra h; exact hd ⟨he,by omega⟩)
  rw [flagCut,if_neg hd,← cuts_adj_pos,heightAt,heightAt,if_pos k.isLt,abs_of_nonneg hk]
  have hp := cuts_nonneg a k.val (k.val+1)
  by_cases hn : k.val+1 < r
  · have hs := lv_nonneg X a (k.val+1) hn (by intro he; by_contra h; exact hd ⟨he,by omega⟩)
    have h := lv_diff X a k ⟨k.val+1,hn⟩ (by exact Nat.le_succ _)
    simp only at h
    rw [if_pos hn,abs_of_nonneg hs]
    omega
  have he : X ≠ .D := fun h => hd ⟨h,by omega⟩
  rw [if_neg hn,lv_first X a k.isLt,level,if_neg he,show k.val+1 = r by omega]
  have := cuts_nonneg a k.val r
  omega

theorem height_antitone (a : Row r) : Antitone (heightAt X a) := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases h : i < r
  · exact (height_drop X a ⟨i,h⟩).1
  rw [heightAt,heightAt,if_neg (by omega),if_neg h]

end Seaweed.Standard.Fold
