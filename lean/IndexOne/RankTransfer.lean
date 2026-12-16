import IndexOne.RootCounts
/-!
# From signed coordinate rows to one exact digit at every rank

All statements up to the last theorem hold for an arbitrary incidence
rule on a rank-r classical ground set. The arithmetic uses a positive
base strictly greater than the number of ordered pairs.
-/
noncomputable section
namespace Seaweed.Family
open Cascade
open scoped Classical

def startsAt : Family → ℕ
  | A => 0
  | B | C => 1
  | D => 2

private theorem no_low (X : Family) {r : ℕ} (h : r < X.startsAt) (p : Pair r) :
    ¬ X.test r p := by
  cases X with
  | A => simp [startsAt] at h
  | B | C =>
    have hr : r = 0 := by simp [startsAt] at h; omega
    subst r
    change ¬ RootBits.Test 0 p
    have e (a : Composition (0+1)) : List.ofFn a = [] := by
      exact List.eq_nil_of_length_eq_zero (by simp)
    simp [RootBits.Test,e,RootBits.blocks,RootBits.bitWord,TypeC.parts,TypeC.accepts]
  | D =>
    change r < 2 at h
    change ¬ TypeD.RootTest r p
    rintro (hc|hs)
    · obtain ⟨u,b,he⟩ := TypeD.cross_fork hc
      have he' := congrArg List.length he
      rw [(CutPair.columns r p).property,List.length_append] at he'
      simp at he'
      omega
    · have ht := hs.2.1
      omega

abbrev Rule (r : ℕ) := Composition (r+1) → Row (Fin r)

/-- Extend the absent ranks by zero. -/
def tally (X : Family) (I : (r : ℕ) → Pair r → ℕ) (k r : ℕ) :=
  Nat.card {p : Pair r // X.startsAt ≤ r ∧ I r p = k}

theorem tally_zero (X : Family) (I : (r : ℕ) → Pair r → ℕ)
    (h : ∀ r, X.startsAt ≤ r → ∀ p, I r p = 0 ↔ X.test r p) :
    X.tally I 0 = X.rootCount := by
  funext r
  have he : (fun p : Pair r => X.startsAt ≤ r ∧ I r p = 0) = X.test r := by
    funext p
    apply propext
    by_cases hr : X.startsAt ≤ r
    · simp only [hr,true_and,h r hr]
    · exact iff_of_false (by simp [hr]) (no_low X (lt_of_not_ge hr) p)
  unfold tally rootCount
  rw [he]

theorem pair_card (r : ℕ) : Fintype.card (Pair r) = 4^r := by
  simp only [Pair, TypeB.Pair, Composition, Nat.add_sub_cancel, Fintype.card_prod,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin, ← mul_pow]
  rfl

/-- The smallest odd choice one above 4^r when r is positive.
The extra rank-zero case leaves room for the empty pair. -/
def radix (r : ℕ) : ℕ := if r = 0 then 3 else 4^r + 1

theorem radix_odd (r : ℕ) : Odd (radix r) := by
  cases r with
  | zero => exact ⟨1,rfl⟩
  | succ r =>
    refine ⟨2*4^r,?_⟩
    simp only [radix, Nat.succ_ne_zero, ↓reduceIte,pow_succ]
    omega

instance (r : ℕ) : NeZero (radix r) := ⟨(radix_odd r).pos.ne'⟩

theorem radix_large (r : ℕ) : Fintype.card (Pair r) < radix r := by
  rw [pair_card,radix]
  split
  · subst r; decide
  · omega

def digit {r : ℕ} (rows : Rule r) (k : ℕ) :=
  (score ℚ rows (radix r) / (radix r)^(r+k)) % radix r

theorem digit_eq {r : ℕ} (rows : Rule r) (k : ℕ) :
    digit rows k = Nat.card {p : Pair r // idx ℚ rows p.1 p.2 = k} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simpa only [digit,Fintype.card_fin] using
    Cascade.all_digits ℚ rows (radix_odd r) (radix_large r) k

theorem independent_field {r : ℕ} (rows : Rule r) (K : Type) [Field K]
    [NeZero (2 : K)] (a b : Composition (r+1)) :
    idx K rows a b = idx ℚ rows a b := by
  simp only [idx,Profile.indexValue,jointRank,Function.comp_apply,
    rank_invariance K ℚ]

end Seaweed.Family
