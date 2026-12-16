import IndexOne.BCDLayerBase
import IndexOne.BCDSigned

/-!
# Signed B, C and D roots are distinct and have nonzero heights

Recover the first endpoint by testing indicator vectors. At a fixed
first endpoint, the second endpoint is distinguished by a negative
or positive second coefficient. A tip has no second endpoint.
-/
namespace Seaweed.Standard.Fold
open Family
variable {r : ℕ}

def heights (r : ℕ) : Fin r → ℤ := fun i => (r : ℤ) - i.val

theorem height_pos (X : Family) (t : Tag r) (ht : Valid X t) :
    0 < evalZ X t (heights r) := by
  cases t with
  | diff i j | plus i j =>
    have h := Fin.lt_iff_val_lt_val.mp (show i < j from ht)
    simp only [evalZ,heights]
    omega
  | tip i =>
    simp only [evalZ,heights]
    split <;> omega

private def point (k : ℕ) (i : Fin r) : ℤ := if i.val = k then 1 else 0

private theorem lead (X : Family) (t : Tag r) (ht : Valid X t) :
    0 < evalZ X t (point (start t)) := by
  cases t with
  | diff i j | plus i j =>
    have hn := (show i < j from ht).ne'
    simp [evalZ,point,start,Fin.val_inj,hn]
  | tip i =>
    simp [evalZ,point,start]
    split <;> decide

private theorem skip (X : Family) (t : Tag r) (ht : Valid X t) (k : ℕ) (hk : k < start t) :
    evalZ X t (point k) = 0 := by
  cases t with
  | diff i j | plus i j =>
    have h := Fin.lt_iff_val_lt_val.mp (show i < j from ht)
    rw [start] at hk
    simp [evalZ,point,hk.ne',(lt_trans hk h).ne']
  | tip i =>
    rw [start] at hk
    simp [evalZ,point,hk.ne']

private theorem start_eq (X : Family) {t u : Tag r} (ht : Valid X t) (hu : Valid X u)
    (h : ∀ k, evalZ X t (point k) = evalZ X u (point k)) : start t = start u := by
  rcases lt_trichotomy (start t) (start u) with he|he|he
  · have hp := lead X t ht
    rw [h,skip X u hu _ he] at hp
    exact (lt_irrefl _ hp).elim
  · exact he
  · have hp := lead X u hu
    rw [← h,skip X t ht _ he] at hp
    exact (lt_irrefl _ hp).elim

private theorem distinguish (X : Family) {t u : Tag r} (ht : Valid X t) (hu : Valid X u)
    (h : ∀ k, evalZ X t (point k) = evalZ X u (point k)) : t = u := by
  have he := start_eq X ht hu h
  cases t with
  | diff i j | plus i j =>
    have hij := (show i < j from ht).ne
    have hj := h j.val
    cases u with
    | diff i' j' | plus i' j' =>
      have hi : i = i' := Fin.ext he
      subst i'
      by_cases e : j = j'
      · subst j'
        first | rfl | norm_num [evalZ,point,Fin.val_inj,hij] at hj
      · simp [evalZ,point,Fin.val_inj,hij,Ne.symm e] at hj
    | tip i' =>
      have hi : i = i' := Fin.ext he
      subst i'
      simp [evalZ,point,Fin.val_inj,hij] at hj
  | tip i =>
    cases u with
    | diff i' j | plus i' j =>
      have hi : i = i' := Fin.ext he
      subst i'
      have hij := (show i < j from hu).ne
      have hj := h j.val
      simp [evalZ,point,Fin.val_inj,hij] at hj
    | tip i' => exact congrArg Tag.tip (Fin.ext he)

variable (K : Type) [Field K] [CharZero K] (X : Family)

theorem root_injective {t u : Tag r} (ht : Valid X t) (hu : Valid X u)
    (e : root K X t = root K X u) : t = u := by
  apply distinguish X ht hu
  intro k
  suffices h : (evalZ X t (point k) : K) = (evalZ X u (point k) : K) from Int.cast_injective h
  rw [← root_int,← root_int,e]

theorem root_not_neg {t u : Tag r} (ht : Valid X t) (hu : Valid X u) :
    root K X t ≠ -root K X u := by
  intro e
  have hh := DFunLike.congr_fun e (fun i => (heights r i : K))
  rw [LinearMap.neg_apply,root_int,root_int,← Int.cast_neg] at hh
  have he := Int.cast_injective hh
  have := height_pos X t ht
  have := height_pos X u hu
  omega

theorem signedRoot_injective (p : Pair r) : Function.Injective (signedRoot K X p) := by
  rintro (t|t) (u|u) he
  · exact congrArg Sum.inl (Subtype.ext (root_injective K X t.property.1 u.property.1 he))
  · exact (root_not_neg K X t.property.1 u.property.1 he).elim
  · exact (root_not_neg K X u.property.1 t.property.1 he.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (root_injective K X t.property.1 u.property.1
      (neg_injective he)))

end Seaweed.Standard.Fold
