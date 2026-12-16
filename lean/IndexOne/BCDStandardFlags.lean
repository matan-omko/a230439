import IndexOne.BCDFlagLevels

/-! # Classical parabolics as stabilizers of the standard coordinate flags

A cut at k selects a (k+1)-dimensional coordinate subspace. In D the
two final bits are read together. Exactly one selects a maximal isotropic
space, with the two possible signs, and both select the common
codimension-one space in those two maximal spaces. The opposite flag
uses the same coordinates reflected across the anti-diagonal.
-/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix

variable (K : Type) [Field K] (X : Family) {r : ℕ}

/-- The first k+1 coordinate vectors in the signed order, reflected in the
opposite flag. -/
def standardFlag (a : Row r) (op : Bool) (k : Fin r) : Submodule K (Point X r → K) where
  carrier := {x | ∀ i, k.val < flagIndex X a (if op then i.rev else i) → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro c x hx i hi
    rw [Pi.smul_apply,hx i hi,smul_zero]

def PreservesStandardFlag (a : Row r) (op : Bool) (m : Mat K X r) : Prop :=
  ∀ k : Fin r, flagCut X a k → ∀ x ∈ standardFlag K X a op k,
    m *ᵥ x ∈ standardFlag K X a op k

theorem standardFlag_eq (a : Row r) (op : Bool) (w : Point X r → ℤ)
    (hw : ∀ i, heightAt X a (flagIndex X a (if op then i.rev else i)) = max (w i) 0)
    (k : Fin r) (t : ℤ) (hl : heightAt X a (k.val+1) < t) (hu : t ≤ heightAt X a k.val) :
    standardFlag K X a op k = flag K X w t := by
  have h₀ : 0 ≤ heightAt X a (k.val+1) := by unfold heightAt; split <;> simp
  have he (i : Point X r) :
      k.val < flagIndex X a (if op then i.rev else i) ↔ w i < t := by
    constructor
    · intro h
      have hh := (height_antitone X a (Nat.succ_le_of_lt h)).trans_lt hl
      rw [hw] at hh
      exact (le_max_left _ _).trans_lt hh
    intro h
    by_contra! hn
    have hh := hu.trans (height_antitone X a hn)
    rw [hw] at hh
    exact not_lt_of_ge hh (max_lt h (h₀.trans_lt hl))
  ext x
  change (∀ i, _ → x i = 0) ↔ (∀ i, w i < t → x i = 0)
  simp only [he]

theorem stabilizes_iff_standard (a : Row r) (op : Bool) (w : Point X r → ℤ)
    (hw : ∀ i, heightAt X a (flagIndex X a (if op then i.rev else i)) = max (w i) 0)
    (m : Mat K X r) :
    Stabilizes K X w m ↔ PreservesStandardFlag K X a op m := by
  constructor
  · intro hs k hk
    have hl := (height_drop X a k).2.mpr hk
    have h₀ : 0 ≤ heightAt X a (k.val+1) := by unfold heightAt; split <;> simp
    rw [standardFlag_eq K X a op w hw k _ hl le_rfl]
    exact hs _ (h₀.trans_lt hl)
  intro hs t ht
  have hr : heightAt X a r < t := by simpa only [heightAt,lt_self_iff_false,if_false] using ht
  have hex : ∃ j : ℕ, heightAt X a j < t := ⟨r,hr⟩
  have hb : Nat.find hex ≤ r := Nat.find_min' hex hr
  have hl := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero =>
    rw [h] at hl
    intro x hx
    have ex : x = 0 := by
      funext i
      have hi := (height_antitone X a
        (Nat.zero_le (flagIndex X a (if op then i.rev else i)))).trans_lt hl
      rw [hw] at hi
      exact hx i ((le_max_left _ _).trans_lt hi)
    rw [ex,mulVec_zero]
    exact Submodule.zero_mem _
  | succ j =>
    have hj : j < r := by omega
    have hu : t ≤ heightAt X a j := not_lt.mp (Nat.find_min hex (show j < Nat.find hex by omega))
    rw [h] at hl
    rw [← standardFlag_eq K X a op w hw ⟨j,hj⟩ t hl hu]
    exact hs ⟨j,hj⟩ ((height_drop X a ⟨j,hj⟩).2.mp (hl.trans_le hu))

theorem upper_standard (hx : X ≠ .A) (a : Row r) (m : Mat K X r) :
    m ∈ upperParabolic K X a ↔ mᵀ * formM K X r + formM K X r * m = 0 ∧
        PreservesStandardFlag K X a false m := by
  rw [upper_flag K X hx]
  exact and_congr_right (fun _ => stabilizes_iff_standard K X a false _
    (height_index X hx a) m)

theorem lower_standard (hx : X ≠ .A) (a : Row r) (m : Mat K X r) :
    m ∈ lowerParabolic K X a ↔ mᵀ * formM K X r + formM K X r * m = 0 ∧
        PreservesStandardFlag K X a true m := by
  rw [lower_flag K X hx]
  exact and_congr_right (fun _ => stabilizes_iff_standard K X a true _
    (by intro i; simpa only [ite_true,lv_rev X hx] using height_index X hx a i.rev) m)

/-- The generated matrix seaweed is precisely the common stabilizer of
the two chosen flags inside the split classical algebra. -/
theorem mem_iff_standard_flags [CharZero K] (hx : X ≠ .A) (hr : X.startsAt ≤ r)
    (p : Pair r) (m : Mat K X r) :
    m ∈ algebra K X r p ↔ mᵀ * formM K X r + formM K X r * m = 0 ∧
      PreservesStandardFlag K X p.2 false m ∧ PreservesStandardFlag K X p.1 true m := by
  rw [← show upperParabolic K X p.2 ⊓ lowerParabolic K X p.1 = algebra K X r p
      from intersection_eq K X hx hr p.2 p.1,
    LieSubalgebra.mem_inf,upper_standard K X hx,lower_standard K X hx]
  tauto

end Seaweed.Standard.Fold
