import IndexOne.ExposureDefs
import IndexOne.JRContract
import IndexOne.TypeD

/-!
# Exposure on both rows of an accepted terminal

The head contraction subtracts the same length from two nonempty prefixes
and preserves their total number of odd blocks.  A prefix reaching past
the opposite endpoint retains its entire remaining suffix under contraction.
-/

namespace Seaweed.Cert
open TypeC (shrink accepts)
open TypeD (reduce tailOK)
open JR (shrink_append shrink_sum)

private theorem shrink_parity {x y : ℕ} (h : x < y) :
    ((y - x) - (x % (y-x))) % 2 + x % (y-x) % 2 = x % 2 + y % 2 := by
  have := Nat.mod_lt x (show 0 < y-x by omega)
  by_cases he : (y-x)%2 = 0
  · have hm := congrArg (fun z => z % 2) (Nat.mod_add_div x (y-x))
    dsimp only at hm
    rw [Nat.add_mod, Nat.mul_mod, he, Nat.zero_mul] at hm
    omega
  · omega

private theorem odds_cons (x : ℕ) (xs : List ℕ) :
    odds (x :: xs) = x % 2 + odds xs := by
  simp [odds]

private theorem odds_le (xs : List ℕ) : odds xs ≤ xs.sum := by
  induction xs with
  | nil => simp [odds]
  | cons x xs ih =>
    rw [odds_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mod_le x 2) ih

theorem shrink_odds {x y : ℕ} (h : x < y) (l : List ℕ) :
    odds (shrink x y l) = x % 2 + y % 2 + odds l := by
  have := shrink_parity h
  unfold shrink
  dsimp only
  split <;> simp only [odds_cons] <;> omega

private def Proper (xs ys : List ℕ) : Prop :=
  ∀ ⦃p q : List ℕ⦄, p <+: xs → q <+: ys →
    odds p + odds q ≤ gap p.sum q.sum ∧ (p.sum = q.sum → p.sum = 0)

private def Beyond (T : List ℕ → Prop) (xs ys : List ℕ) : Prop :=
  ∀ p u, p ++ u = xs → ys.sum < p.sum → T u

private structure Safe (T : List ℕ → Prop) (xs ys : List ℕ) : Prop where
  bounds : Proper xs ys
  left : Beyond T xs ys
  right : Beyond T ys xs

variable {T : List ℕ → Prop} {x y : ℕ} {xs ys : List ℕ}

private theorem flip_safe (h : Safe T xs ys) : Safe T ys xs := by
  refine ⟨?_, h.right, h.left⟩
  intro p q hp hq
  have := h.bounds hq hp
  unfold gap at *
  omega

private theorem safe_nil (h : ∀ p u, p ++ u = ys → T u) : Safe T [] ys := by
  constructor
  · intro p q hp _
    have hp' : p = [] := by simpa using hp
    subst p
    simpa [odds, gap] using odds_le q
  · intro p u e hlt
    have hp : p = [] := (List.append_eq_nil_iff.mp e).1
    simp [hp] at hlt
  · intro p u e _
    exact h p u e

private theorem safe_cons (h : x < y) (ih : Safe T xs (shrink x y ys)) :
    Safe T (x :: xs) (y :: ys) := by
  constructor
  · intro p q hp hq
    cases p with
    | nil =>
      simpa [odds, gap] using odds_le q
    | cons a p =>
      obtain ⟨rfl,ha⟩ := List.cons_prefix_cons.mp hp
      cases q with
      | nil =>
        simpa [odds, gap] using odds_le (a :: p)
      | cons b q =>
        obtain ⟨rfl,hb⟩ := List.cons_prefix_cons.mp hq
        have hq' : shrink a b q <+: shrink a b ys := by
          obtain ⟨l,rfl⟩ := hb
          exact ⟨l,(shrink_append a b q l).symm⟩
        have hs := ih.bounds ha hq'
        rw [shrink_odds h, shrink_sum h] at hs
        rw [odds_cons, odds_cons, List.sum_cons, List.sum_cons]
        unfold gap at *
        omega
  · intro p u e hlt
    cases p with
    | nil => simp at hlt
    | cons a p =>
      obtain ⟨rfl,he⟩ := List.cons.inj e
      apply ih.left p u he
      rw [shrink_sum h]
      rw [List.sum_cons, List.sum_cons] at hlt
      omega
  · intro p u e hlt
    cases p with
    | nil => simp at hlt
    | cons b p =>
      obtain ⟨rfl,he⟩ := List.cons.inj e
      apply ih.right (shrink x b p) u
      · change p ++ u = ys at he
        rw [← shrink_append, he]
      · rw [shrink_sum h]
        rw [List.sum_cons, List.sum_cons] at hlt
        omega

private def Ones (u : List ℕ) := ∀ x ∈ u, x = 1
private def GoodD (t : ℕ) (u : List ℕ) := u = [] ∨ tailOK t u = true

private theorem ones_suffix (p u : List ℕ) (h : (p ++ u).all (· == 1) = true) :
    Ones u := by
  simpa [Ones, List.all_eq_true] using (Bool.and_eq_true_iff.mp
    ((List.all_append).symm ▸ h : (p.all (· == 1) && u.all (· == 1)) = true)).2

private theorem goodD_suffix {t : ℕ} (p u : List ℕ) (h : tailOK t (p ++ u) = true) :
    GoodD t u := by
  by_cases hu : u = []
  · exact .inl hu
  refine .inr ?_
  unfold tailOK at *
  split at h <;> rename_i he
  · rw [if_pos he]
    simpa [List.all_eq_true] using ones_suffix p u h
  rw [if_neg he]
  rw [List.reverse_append] at h
  cases e : u.reverse with
  | nil => exact (hu (by simpa using e)).elim
  | cons x v =>
    simp only [e, List.cons_append, List.all_append, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨h.1,h.2.1⟩

private theorem c_safe {n : ℕ} (h : accepts n xs ys = true) : Safe Ones xs ys := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> cases ys
    · simp [accepts] at h
    · rw [accepts] at h
      apply safe_nil
      rintro p u e
      exact ones_suffix p u (by rw [e]; exact (Bool.and_eq_true_iff.mp h).2)
    · rw [accepts] at h <;> [skip; simp]
      apply flip_safe
      apply safe_nil
      rintro p u e
      exact ones_suffix p u (by rw [e]; exact (Bool.and_eq_true_iff.mp h).2)
    · simp [accepts] at h
  | succ n ih =>
    cases xs <;> cases ys
    · simp [accepts] at h
    · rw [accepts] at h
      apply safe_nil
      rintro p u e
      exact ones_suffix p u (by rw [e]; exact (Bool.and_eq_true_iff.mp h).2)
    · rw [accepts] at h <;> [skip; simp]
      apply flip_safe
      apply safe_nil
      rintro p u e
      exact ones_suffix p u (by rw [e]; exact (Bool.and_eq_true_iff.mp h).2)
    rw [accepts] at h
    split at h
    · exact safe_cons (by assumption) (ih h)
    split at h
    · exact flip_safe (safe_cons (by assumption) (flip_safe (ih h)))
    contradiction

private theorem d_safe {n t : ℕ} (h : reduce t n xs ys = true) : Safe (GoodD t) xs ys := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil =>
      rw [reduce] at h
      exact safe_nil fun p u e => goodD_suffix p u (by rwa [e])
    | cons x xs =>
      cases ys with
      | nil =>
        rw [reduce] at h <;> [skip; simp]
        exact flip_safe (safe_nil fun p u e => goodD_suffix p u (by rwa [e]))
      | cons y ys => simp [reduce] at h
  | succ n ih =>
    cases xs with
    | nil =>
      rw [reduce] at h
      exact safe_nil fun p u e => goodD_suffix p u (by rwa [e])
    | cons x xs =>
      cases ys with
      | nil =>
        rw [reduce] at h <;> [skip; simp]
        exact flip_safe (safe_nil fun p u e => goodD_suffix p u (by rwa [e]))
      | cons y ys =>
        rw [reduce] at h
        split at h
        · exact safe_cons (by assumption) (ih h)
        split at h
        · exact flip_safe (safe_cons (by assumption) (flip_safe (ih h)))
        contradiction

theorem c_exposure {n : ℕ} {xs ys : List ℕ} (h : accepts n xs ys = true)
    {p q : List ℕ} (hp : p <+: xs) (hq : q <+: ys) :
    odds p + odds q ≤ gap p.sum q.sum :=
  ((c_safe h).bounds hp hq).1

theorem c_no_common {n : ℕ} {xs ys : List ℕ} (h : accepts n xs ys = true)
    {p q : List ℕ} (hp : p <+: xs) (hq : q <+: ys) (he : p.sum = q.sum) :
    p.sum = 0 :=
  ((c_safe h).bounds hp hq).2 he

theorem c_tail {n : ℕ} {xs ys : List ℕ} (h : accepts n xs ys = true)
    (p u : List ℕ) (e : p ++ u = xs) (hlt : ys.sum < p.sum) :
    ∀ x ∈ u, x = 1 :=
  (c_safe h).left p u e hlt

theorem c_swap {n : ℕ} {xs ys : List ℕ} (h : accepts n xs ys = true) :
    accepts n ys xs = true := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simpa only [accepts] using h
  | succ n ih =>
    cases xs <;> cases ys <;> try simpa only [accepts] using h
    rename_i x xs y ys
    rcases lt_trichotomy x y with hl | he | hg
    · simp only [accepts, hl, not_lt.mpr hl.le, if_true, if_false] at h ⊢
      exact ih h
    · simp [accepts, he] at h
    · simp only [accepts, hg, not_lt.mpr hg.le, if_true, if_false] at h ⊢
      exact ih h

theorem d_exposure {n t : ℕ} {xs ys : List ℕ} (h : reduce t n xs ys = true)
    {p q : List ℕ} (hp : p <+: xs) (hq : q <+: ys) :
    odds p + odds q ≤ gap p.sum q.sum :=
  ((d_safe h).bounds hp hq).1

theorem d_no_common {n t : ℕ} {xs ys : List ℕ} (h : reduce t n xs ys = true)
    {p q : List ℕ} (hp : p <+: xs) (hq : q <+: ys) (he : p.sum = q.sum) :
    p.sum = 0 :=
  ((d_safe h).bounds hp hq).2 he

theorem d_tail {n t : ℕ} {xs ys : List ℕ} (h : reduce t n xs ys = true)
    (p u : List ℕ) (e : p ++ u = xs) (hlt : ys.sum < p.sum) :
    u = [] ∨ tailOK t u = true :=
  (d_safe h).left p u e hlt

theorem d_swap {n t : ℕ} {xs ys : List ℕ} (h : reduce t n xs ys = true) :
    reduce t n ys xs = true := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simpa only [reduce] using h
  | succ n ih =>
    cases xs <;> cases ys <;> try simpa only [reduce] using h
    rename_i x xs y ys
    rcases lt_trichotomy x y with hl | he | hg
    · simp only [reduce, hl, not_lt.mpr hl.le, if_true, if_false] at h ⊢
      exact ih h
    · simp [reduce, he] at h
    · simp only [reduce, hg, not_lt.mpr hg.le, if_true, if_false] at h ⊢
      exact ih h

end Seaweed.Cert
