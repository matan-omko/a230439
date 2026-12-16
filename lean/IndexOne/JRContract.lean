import IndexOne.JRPal

/-!
# Head contraction via Boolean colourings

When the two initial blocks have sizes x < y, reflection through x and
then through y translates by k = y - x. Thus the last k values determine
every value of the larger block. On those k positions the two mirror tests
become independent palindrome tests of widths k - x % k and x % k.
-/
namespace Seaweed.JR
open TypeC (shrink)
variable {x y : ℕ} {f : ℕ → Bool}

def rot (x k i : ℕ) := (i + (k-x%k)) % k

theorem rot_tail {k i : ℕ} (hi : i < k) : rot x k (x+i) = i := by
  have hb := Nat.mod_lt x (by omega : 0 < k)
  unfold rot
  rw [show x+i+(k-x%k) = x + (k-x%k) + i by omega,
    ← Nat.mod_add_mod, ← Nat.mod_add_mod x k (k-x%k),
    show x%k + (k-x%k) = k by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hi]

private theorem rot_raw {k i : ℕ} (hi : i < k) :
    rot x k i = if i < x % k then k - x%k + i else i - x%k := by
  have hb := Nat.mod_lt x (by omega : 0 < k)
  unfold rot
  split
  · rw [Nat.mod_eq_of_lt (show i+(k-x%k) < k by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (show i+(k-x%k) ≥ k by omega),
        Nat.mod_eq_of_lt (show i+(k-x%k)-k < k by omega)]
    omega

private theorem rot_mirror {k n i : ℕ} (hk : 0 < k) (hn : n % k = x % k) (hi : i < n) :
    rot x k (n-1-i) = k-1-(i%k) := by
  have hb := Nat.mod_lt x hk
  have h := Nat.mod_add_mod_eq (a := n-1-i+(k-x%k)) (b := i) (c := k)
  rw [show n-1-i+(k-x%k)+i = n + (k-1-x%k) by omega,
      ← Nat.mod_add_mod n k _, hn, show x%k+(k-1-x%k) = k-1 by omega,
      Nat.mod_eq_of_lt (show k-1 < k by omega)] at h
  have h₁ := Nat.mod_lt (n-1-i+(k-x%k)) hk
  have h₂ := Nat.mod_lt i hk
  unfold rot
  split at h <;> omega

private theorem periodic {k : ℕ} (hk : 0 < k) (hx : Pal x f) (hy : Pal (x+k) f)
    (i : ℕ) (hi : i < x+k) : f i = f (x + rot x k i) := by
  by_cases h : i < x
  · have step : f i = f (i+k) := by
      rw [← hx i h, ← hy (x-1-i) (by omega)]
      rw [show x+k-1-(x-1-i) = i+k by omega]
    rw [step, periodic hk hx hy (i+k) (by omega)]
    unfold rot
    rw [show i+k+(k-x%k) = i+(k-x%k)+k by omega, Nat.add_mod_right]
  · have he : i = x+(i-x) := by omega
    exact congrArg f (by conv => rhs; rw [he,rot_tail (show i-x < k by omega)]
                         exact he)
termination_by x+k-i

private theorem pair_iff {k : ℕ} (hk : 0 < k) (g : ℕ → Bool) :
    (∀ i < k, g (k-1-i) = g (rot x k i)) ↔
      Pal (k-x%k) g ∧ Pal (x%k) (fun j => g (k-x%k+j)) := by
  have hb := Nat.mod_lt x hk
  constructor
  · intro h
    constructor
    · intro i hi
      have ht : i+x%k < k := by omega
      have e := h _ ht
      rw [rot_raw ht,if_neg (by omega),show i+x%k-x%k=i by omega,
        show k-1-(i+x%k)=k-x%k-1-i by omega] at e
      exact e
    · intro i hi
      have ht : i < k := by omega
      have e := h _ ht
      rw [rot_raw ht,if_pos hi,
        show k-1-i=k-x%k+(x%k-1-i) by omega] at e
      exact e
  · rintro ⟨hl,hr⟩ i hi
    rw [rot_raw hi]
    split
    · rename_i he
      rw [show k-1-i=k-x%k+(x%k-1-i) by omega]
      exact hr _ he
    · rw [show k-1-i=k-x%k-1-(i-x%k) by omega]
      exact hl _ (by omega)

/-- Simultaneous palindrome tests on the original heads both restrict
and extend uniquely onto the two contracted blocks. -/
theorem contract {k : ℕ} (hk : 0 < k) :
    (Pal x f ∧ Pal (x+k) f) ↔
      (∀ i < x+k, f i = f (x + rot x k i)) ∧
      Pal (k-x%k) (fun j => f (x+j)) ∧
      Pal (x%k) (fun j => f (x+(k-x%k+j))) := by
  let g (i : ℕ) := f (x+i)
  change _ ↔ _ ∧ Pal _ g ∧ Pal _ (fun j => g _)
  rw [← pair_iff hk g]
  constructor
  · rintro ⟨hx,hy⟩
    have h := periodic hk hx hy
    refine ⟨h,?_⟩
    intro i hi
    have e := hy i (by omega)
    rw [h i (by omega), h (x+k-1-i) (by omega),
      rot_mirror hk (Nat.add_mod_right x k) (show i < x+k by omega),Nat.mod_eq_of_lt hi] at e
    exact e
  · rintro ⟨h,hu⟩
    have hf (n : ℕ) (hn : n ≤ x+k) (hr : n % k = x % k) : Pal n f := by
      intro i hi
      rw [h i (by omega),h (n-1-i) (by omega), rot_mirror hk hr hi]
      have e := hu (i%k) (Nat.mod_lt _ hk)
      simpa only [g,rot,Nat.mod_add_mod] using e
    exact ⟨hf _ (by omega) rfl,hf _ le_rfl (Nat.add_mod_right _ _)⟩

theorem shrink_append (x y : ℕ) (p q : List ℕ) :
    shrink x y (p ++ q) = shrink x y p ++ q := by
  unfold shrink
  dsimp only
  split <;> rfl

theorem shrink_sum (h : x < y) (ys : List ℕ) :
    (shrink x y ys).sum = y-x + ys.sum := by
  have hb := Nat.mod_lt x (by omega : 0 < y-x)
  unfold shrink
  dsimp only
  split <;> simp only [List.sum_cons] <;> omega

theorem shrink_pos (h : x < y) {ys : List ℕ} (hy : ∀ i ∈ ys, 0 < i) :
    ∀ i ∈ shrink x y ys, 0 < i := by
  have hb := Nat.mod_lt x (by omega : 0 < y-x)
  unfold shrink
  dsimp only
  split <;> simp only [List.forall_mem_cons]
  · exact ⟨by omega,hy⟩
  · exact ⟨by omega,by omega,hy⟩

private theorem flat_shrink {k : ℕ} (hk : 0 < k) (ys : List ℕ) (g : ℕ → Bool) :
    Flat (shrink x (x+k) ys) g ↔
    (Pal (k-x%k) g ∧ Pal (x%k) (fun j => g (k-x%k+j))) ∧
      Flat ys (fun j => g (k+j)) := by
  have hb := Nat.mod_lt x hk
  unfold shrink
  simp only [Nat.add_sub_cancel_left]
  split
  · rename_i he
    simp [he,Flat,Pal]
  · simp only [Flat,← Nat.add_assoc,show k-x%k+x%k=k by omega,and_assoc]

theorem both_flat {k : ℕ} (hk : 0 < k) (xs ys : List ℕ) :
    Flat (x::xs) f ∧ Flat ((x+k)::ys) f ↔
    (∀ i < x+k, f i = f (x + rot x k i)) ∧ Flat xs (fun i => f (x+i)) ∧
      Flat (shrink x (x+k) ys) (fun i => f (x+i)) := by
  rw [Flat,Flat,flat_shrink hk,and_and_and_comm, contract hk]
  simp only [Nat.add_assoc]
  tauto

theorem conn_swap (xs ys : List ℕ) : Conn xs ys ↔ Conn ys xs := by
  unfold Conn
  rw [max_comm]
  constructor <;> intro h f a b <;> exact h f b a

/-- The restriction of an invariant colouring to the surviving positions
has a unique extension. In particular, connectivity is unchanged. -/
theorem conn_shrink (h : x < y) (xs ys : List ℕ) :
    Conn (x :: xs) (y :: ys) ↔ Conn xs (shrink x y ys) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
  have hk : 0 < k := by omega
  have hsum : max (x::xs).sum ((x+k)::ys).sum =
      x + max xs.sum (shrink x (x+k) ys).sum := by
    rw [shrink_sum h, List.sum_cons, List.sum_cons]
    omega
  constructor
  · intro hc g h₁ h₂ i hi
    let ff (j : ℕ) := if j < x then g (rot x k j) else g (j-x)
    have ht (j : ℕ) : ff (x+j) = g j := by simp [ff]
    have ht' : (fun j => ff (x+j)) = g := funext ht
    have he : Flat (x :: xs) ff ∧ Flat ((x+k) :: ys) ff := by
      rw [both_flat hk, ht']
      refine ⟨?_,h₁,h₂⟩
      intro j hj
      rw [ht]
      unfold ff
      split
      · rfl
      · have hr : rot x k j = j-x := by
          conv => lhs; rw [show j=x+(j-x) by omega]
          exact rot_tail (by omega)
        rw [hr]
    have H := hc ff he.1 he.2
    rw [hsum] at H
    rw [← ht i, ← ht 0]
    exact (H _ (by omega)).trans (H _ (by omega)).symm
  · intro hc g h₁ h₂ i hi
    obtain ⟨hp,hx,hy⟩ := (both_flat hk xs ys).mp ⟨h₁,h₂⟩
    have H := hc _ hx hy
    have hb : k ≤ max xs.sum (shrink x (x+k) ys).sum := by
      rw [shrink_sum h]
      omega
    have he (j : ℕ) (hj : j < max (x::xs).sum ((x+k)::ys).sum) : g j = g x := by
      rw [hsum] at hj
      by_cases e : j < x
      · rw [hp j (by omega)]
        exact H _ ((Nat.mod_lt _ hk).trans_le hb)
      · conv => lhs; rw [show j=x+(j-x) by omega]
        exact H (j-x) (by omega)
    exact (he _ hi).trans (he 0 (by omega)).symm

theorem flat_const (xs : List ℕ) (hf : ∀ i, f i = false) : Flat xs f := by
  induction xs generalizing f with
  | nil => trivial
  | cons x xs ih =>
    rw [Flat]
    exact ⟨fun i _ => (hf _).trans (hf _).symm, ih (fun i => hf _)⟩

theorem not_conn_eq (hx : 0 < x) (xs ys : List ℕ) (h : xs.sum ≠ ys.sum) :
    ¬Conn (x::xs) (x::ys) := by
  let g (i : ℕ) := decide (i < x)
  have H (s : List ℕ) : Flat (x :: s) g := by
    rw [Flat]
    constructor
    · intro i hi
      simp [g,hi,show x-1-i<x by omega]
    · exact flat_const s (fun i => by simp [g])
  intro hc
  have e := hc g (H xs) (H ys) x (by simp only [List.sum_cons]; omega)
  simp [g,hx] at e

end Seaweed.JR
