import IndexOne.BCDTailOrder
import IndexOne.BCDGenBracket
import IndexOne.BCDCoords

/-!
# Partner brackets at the end of a Dynkin diagram

In type C one interval contributes its difference and its sum.
In B and D the first two coordinates of each successive pair supply
the sum arc. Every later coordinate pairs a difference with a sum,
and in type B the short roots of the two coordinates also pair.
-/
namespace Seaweed.Standard.Fold
open Family

variable (K : Type) [Field K] {r : ℕ} (d : ℕ)

theorem good_tip_B (a b : Fin r) (h : a < b) (hc : tailMid .B d (.plus a b)) :
    Good K .B (tailMid .B d) (.tip a) (.tip b) (.plus a b) := by
  refine ⟨hc,?_,?_,tail_before .B d _ _ hc rfl (Or.inl rfl) le_rfl,
    tail_before .B d _ _ hc rfl (Or.inl rfl) h.le,?_,?_⟩
  · simp [hit,evalZ,valAt,h.ne]
  · simp [hit,evalZ,valAt,h.ne']
  · simp [root]
  · rw [← lie_skew,tip_tip_B,neg_ne_zero]
    exact vec_ne K .B (by decide) (.plus a b) h

theorem good_cross (X : Family) (hx : X ≠ .A) (hy : X ≠ .C)
    (a b i j k : Fin r) (h : a < b) (hbk : b < k) (hc : tailMid X d (.plus a b))
    (e : i = a ∧ j = b ∨ i = b ∧ j = a) :
    Good K X (tailMid X d) (.diff i k) (.plus j k) (.plus a b) := by
  obtain ⟨hai,haj,hik,hjk⟩ : a ≤ i ∧ a ≤ j ∧ i < k ∧ j < k := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  refine ⟨hc,?_,?_,tail_before X d _ _ hc rfl hik hai,
    tail_before X d _ _ hc rfl hjk haj,?_,?_⟩
  · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp (disch := omega) [hit,evalZ,valAt,Fin.ext_iff,if_neg]
  · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp (disch := omega) [hit,evalZ,valAt,Fin.ext_iff,if_neg]
  · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [root] <;> abel
  · rw [diff_plus_right K X hx j i k hjk.ne]
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have he : vec K X (.plus j i) = -vec K X (.plus i j) := by simp [vec,hy]
      rw [he,neg_ne_zero]
      exact vec_ne K X hx _ h
    · exact vec_ne K X hx _ h

theorem good_C [CharZero K] (i j : Fin r) (h : i < j) (hd : d ≤ i.val) :
    Good K .C (tailMid .C d) (.diff i j) (.plus i j) (.tip i) := by
  have hc : tailMid .C d (.tip i) := ⟨hd,Or.inl rfl⟩
  refine ⟨hc,?_,?_,tail_before .C d _ _ hc rfl h le_rfl,
    tail_before .C d _ _ hc rfl h le_rfl,?_,?_⟩
  · simp [hit,evalZ,valAt,h.ne']
  · simp [hit,evalZ,valAt,h.ne']
  · simp [root,two_smul]
  · rw [diff_plus_C K i j h.ne]
    exact smul_ne_zero two_ne_zero (vec_ne K .C (by decide) _ (Or.inr rfl))

end Seaweed.Standard.Fold
