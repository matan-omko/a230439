import IndexOne.BCDArcOrder
import IndexOne.BCDGenBracket
import IndexOne.BCDCoords

/-! # Nonzero partner brackets on each completed interval -/
namespace Seaweed.Standard.Fold
open Family

variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A)
    {r : ℕ} {xs : List ℕ} {d : ℕ} {s : Bool}

include hx in
private theorem good_arc {i k j : Fin r} (h : i < k) (g : k < j) (ha : Arc xs d i j) :
    Good K X (basic (Arc xs d) s) (ordinary s i k) (ordinary s k j) (ordinary s i j) := by
  have hij := h.trans g
  have hl : k.val < j.val := g
  have hn : ¬(s = true ∧ k.val+1=r) := by omega
  refine ⟨⟨i,j,hij,ha,rfl⟩,?_,?_,
    arc_before X hij ha le_rfl hij.le h.le g.le,arc_before X hij ha h.le g.le hij.le le_rfl,
    ?_,?_⟩
  · simp only [ordinary,if_neg hn]
    split <;> simp [hit,evalZ,valAt,h.ne,h.ne',g.ne,hij.ne]
  · unfold ordinary
    split <;> simp [hit,evalZ,valAt,h.ne,h.ne',g.ne,g.ne',hij.ne,hij.ne']
  · simp only [ordinary,if_neg hn]
    split <;> simp only [root] <;> abel
  · simp only [ordinary,if_neg hn]
    split
    · rw [diff_plus_left K X hx i k j g.ne]
      exact vec_ne K X hx (.plus i j) hij
    · rw [diff_diff K X hx i k j hij.ne]
      exact vec_ne K X hx (.diff i j) hij

private theorem not_center {M : Tag r → Prop} {c t : Tag r} (ho : Orthogonal X M)
    (hc : M c) (ht : hit X t c = 1) (hv : Valid X c) : ¬ M t := by
  intro h
  by_cases e : t = c
  · rw [e,hit_self X c hv] at ht
    omega
  rw [ho t c h hc e] at ht
  omega

theorem arc_pieces (K : Type) [Field K] [CharZero K] (X : Family) (hx : X ≠ .A)
    {r : ℕ} (xs : List ℕ) (d : ℕ) (s : Bool) (hs : s = true → X = .D)
    (hb : d+xs.sum ≤ r) :
    Pieces K X (basic (r:=r) (Block xs d) s) (basic (Arc xs d) s) := by
  rintro t ⟨i,j,hij,h₁,rfl⟩ hn
  have hn' : ¬ Arc xs d i j := fun h => hn ⟨i,j,hij,h,rfl⟩
  obtain ⟨x,k,y,h,g,ha,hxk,hky,he⟩ := arc_split hij h₁ hn' hb
  have ho := arc_orth X hx xs d s hs hb
  have hg := good_arc K X hx (s := s) h g ha
  have hv : Valid X (ordinary s x y) := by unfold ordinary; split <;> exact h.trans g
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,⟨_,_,g,hky,rfl⟩,not_center X ho hg.1 hg.2.2.1 hv,hg⟩
  · exact ⟨_,_,⟨_,_,h,hxk,rfl⟩,not_center X ho hg.1 hg.2.1 hv,hg.symm⟩

end Seaweed.Standard.Fold
