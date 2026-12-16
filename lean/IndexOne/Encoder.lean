import IndexOne.Parts

/-!
Every exposed irreducible prefix can be stored by a bounded front
followed by an affordable list of instructions. The proof consumes
the final cut first and threads the rest of the script backwards.
-/
namespace Seaweed.Cert
open TypeC (parts Script scripts render)
open TypeC.Op

private def cost : Script → ℕ
  | [] => 0
  | skip :: s => 2 + cost s
  | odd :: s => 2 + cost s
  | even :: s => 2 + cost s
  | turnEven :: s => 16 + cost s
  | turnOdd :: s => 17 + cost s

private theorem affordable {s : Script} {n : ℕ} (h : cost s ≤ n) :
    s ∈ scripts n := by
  induction s generalizing n with
  | nil => rw [scripts]; simp
  | cons op s ih =>
    rw [scripts]
    cases op <;> simp only [cost] at h
    · have h₂ : 2 ≤ n := by omega
      simp [h₂, ih (n := n-2) (by omega)]
    · have h₂ : 2 ≤ n := by omega
      simp [h₂, ih (n := n-2) (by omega)]
    · have h₂ : 2 ≤ n := by omega
      simp [h₂, ih (n := n-2) (by omega)]
    · have h₁ : 16 ≤ n := by omega
      simp [h₁, ih (n := n-16) (by omega)]
    · have h₁ : 17 ≤ n := by omega
      simp [h₁, ih (n := n-17) (by omega)]

private theorem blanks (k : ℕ) (b : Bool) (s : Script) :
    ∃ t, cost t = 2*k + cost s ∧
      render b t = List.replicate (2*k) none ++ render b s := by
  induction k with
  | zero => exact ⟨s, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨t,ht,he⟩ := ih
    refine ⟨skip::t, by rw [cost]; omega, ?_⟩
    rw [render, he, show 2*(k+1) = 2*k+1+1 by omega]
    rw [List.replicate_succ, List.replicate_succ]
    rfl

private theorem extendScript (b c : Bool) (d : ℕ) (s : Script)
    (hd : b ≠ c → 15 ≤ d) :
    ∃ t, cost t ≤ cost s + (d+1) + (if b = c then (d+1)%2 else 0) ∧
      render b t = List.replicate d none ++ some c :: render c s := by
  by_cases hc : b = c
  · subst c
    rw [if_pos rfl]
    by_cases hv : d % 2 = 0
    · obtain ⟨t,ht,he⟩ := blanks (d/2) b (odd::s)
      rw [cost] at ht
      refine ⟨t,by omega,?_⟩
      rw [he, render, show 2*(d/2) = d by omega]
    · obtain ⟨t,ht,he⟩ := blanks (d/2) b (even::s)
      rw [cost] at ht
      refine ⟨t,by omega,?_⟩
      rw [he, render]
      conv => rhs; rw [show d = 2*(d/2)+1 by omega, List.replicate_add]
      rw [List.append_assoc]
      rfl
  · specialize hd hc
    rw [if_neg hc]
    have e : (!b) = c := by cases b <;> cases c <;> simp_all
    by_cases hv : d % 2 = 1
    · obtain ⟨t,ht,he⟩ := blanks ((d-15)/2) b (turnEven::s)
      rw [cost] at ht
      refine ⟨t,by omega,?_⟩
      rw [he, render, e]
      conv => rhs; rw [show d = 2*((d-15)/2)+15 by omega, List.replicate_add]
      rw [List.append_assoc]
    · obtain ⟨t,ht,he⟩ := blanks ((d-16)/2) b (turnOdd::s)
      rw [cost] at ht
      refine ⟨t,by omega,?_⟩
      rw [he, render, e]
      conv => rhs; rw [show d = 2*((d-16)/2)+16 by omega, List.replicate_add]
      rw [List.append_assoc]

private theorem partsBlanks (b c : Bool) (d j : ℕ) :
    parts b j (List.replicate d none ++ [some c]) =
      if c = b then [j+d+1] else [] := by
  induction d generalizing j with
  | zero => simp [parts]
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, parts, if_neg (by simp), ih]
    rw [show j+1+d+1 = j+(d+1)+1 by omega]


private def doneOdds (w : Word) :=
  odds (parts true 0 w) + odds (parts false 0 w)

private theorem oddRow_le (b : Bool) (w : Word) (d : ℕ) (p : Bool)
    (hp : (if p then 1 else 0) = (d+1)%2) :
    oddRow b p w ≤ odds (parts b d w) + 1 := by
  induction w generalizing d p with
  | nil => cases p <;> simp [oddRow, parts, odds]
  | cons a w ih =>
    rw [oddRow, parts]
    split
    · have hs := ih 0 true rfl
      rw [hp]
      unfold odds at *
      rw [List.map_cons, List.sum_cons]
      omega
    · apply ih
      cases p <;> simp at hp ⊢ <;> omega

private theorem total_le (w : Word) :
    Total w ≤ doneOdds w + 2 := by
  unfold Total doneOdds
  have := oddRow_le true w 0 true rfl
  have := oddRow_le false w 0 true rfl
  omega

private theorem strip_blanks (u : Word) :
    ∃ (v : Word) (d : ℕ), u = v ++ List.replicate d none ∧
      (v = [] ∨ ∃ b, Ends b v) := by
  induction u with
  | nil => exact ⟨[],0,rfl,.inl rfl⟩
  | cons a u ih =>
    obtain ⟨v,d,rfl,h⟩ := ih
    rcases h with rfl | ⟨b,hb⟩
    · cases a with
      | none => exact ⟨[], d+1, by simp [List.replicate_succ], .inl rfl⟩
      | some b => exact ⟨[some b],d,by simp,.inr ⟨b,rfl⟩⟩
    · refine ⟨a::v,d,rfl,.inr ⟨b,?_⟩⟩
      obtain ⟨q,rfl⟩ := List.getLast?_eq_some_iff.mp hb
      exact List.getLast?_eq_some_iff.mpr ⟨a::q,rfl⟩

private theorem irred_left (u v : Word) (h : Irred (u ++ v)) : Irred u := by
  rintro x y rfl ⟨b,hx,hy⟩
  apply h x (y ++ v) (List.append_assoc _ _ _)
  refine ⟨b,hx,?_⟩
  cases y with
  | nil => simp [Starts] at hy
  | cons => exact hy

private theorem countStep (v : Word) (d : ℕ) (c : Bool) :
    doneOdds (v ++ (List.replicate d none ++ [some c])) =
      doneOdds v + (v.length - (parts c 0 v).sum + d + 1)%2 := by
  unfold doneOdds
  rw [parts_append true 0 v, parts_append false 0 v, partsBlanks, partsBlanks]
  cases c <;> simp [odds] <;> omega

private theorem switch_distance {w v : Word} {b c : Bool} {d : ℕ}
    (hw : w = v ++ (List.replicate d none ++ [some c]))
    (hb : Ends b v) (hc : Ends c w)
    (hex : Exposed w) (hl : 16 < doneOdds w) (hne : b ≠ c) : 15 ≤ d := by
  have hu : (parts b 0 w).sum = v.length := by
    rw [hw, parts_append, partsBlanks, if_neg (Ne.symm hne), List.append_nil, sum_ends hb]
  have hv := sum_ends hc
  have hz : w.length = v.length + d + 1 := by simp [hw, Nat.add_assoc]
  have he := hex w ⟨[],List.append_nil _⟩
  unfold doneOdds at hl
  unfold gap at he
  cases b <;> cases c <;> first | contradiction | omega

private theorem encodeCore (w : Word) {c : Bool} (hir : Irred w) (hex : Exposed w)
    (he : Ends c w) (s : Script) :
    ∃ (p : Word) (t : Script), Irred p ∧ Total p ≤ 18 ∧
      p.length + cost t ≤ w.length + doneOdds w + cost s ∧
      p ++ render (p.getLast?.join.getD true) t = w ++ render c s := by
  by_cases hl : doneOdds w ≤ 16
  · refine ⟨w,s,hir,by have := total_le w; omega,by omega,?_⟩
    unfold Ends at he
    rw [he]
    rfl
  obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp he
  obtain ⟨v,d,hv,hv'⟩ := strip_blanks u
  have hw : w = v ++ (List.replicate d none ++ [some c]) := by
    rw [hu,hv, List.append_assoc]
  have hstep : doneOdds w = doneOdds v + (v.length - (parts c 0 v).sum + d + 1)%2 :=
    hw.symm ▸ countStep v d c
  obtain ⟨b,hb⟩ : ∃ b, Ends b v := by
    rcases hv' with rfl | h
    · have : doneOdds [] = 0 := rfl
      omega
    · exact h
  have hlen : w.length = v.length + d + 1 := by simp [hw, Nat.add_assoc]
  have hsmall : v.length < w.length := by omega
  have hi : Irred v := irred_left _ _ (hw ▸ hir)
  have hx : Exposed v := by
    intro p hp
    apply hex
    exact hp.trans ⟨_,hw.symm⟩
  obtain ⟨t,ht,et⟩ := extendScript b c d s (switch_distance hw hb he hex (by omega))
  obtain ⟨p,a,hp,hp',ha,ea⟩ := encodeCore v hi hx hb t
  refine ⟨p,a,hp,hp',?_,?_⟩
  · split at ht
    · rename_i h
      subst c
      rw [sum_ends hb, Nat.sub_self, Nat.zero_add] at hstep
      omega
    · omega
  · rw [ea, et, hw]
    simp [List.append_assoc]
termination_by w.length

/-- An exposed irreducible prefix ending in a cut has a front and
script whose total price is bounded by its length plus its odd blocks. -/
theorem encode_prefix {w : Word} {t : ℕ} (hir : Irred w) (hex : Exposed w)
    (ht : odds (parts true 0 w) + odds (parts false 0 w) ≤ t)
    (he : w = [] ∨ ∃ b, Ends b w) :
    ∃ (p : Word) (s : Script), Irred p ∧ Total p ≤ 18 ∧
      s ∈ scripts (w.length+t-p.length) ∧
      p ++ render (p.getLast?.join.getD true) s = w := by
  rcases he with rfl | ⟨c,hc⟩
  · exact ⟨[],[],hir,by decide +kernel,affordable (Nat.zero_le _),rfl⟩
  obtain ⟨p,s,hp,hp',hs,he⟩ := encodeCore w hir hex hc []
  have h : doneOdds w ≤ t := ht
  rw [cost] at hs
  exact ⟨p,s,hp,hp',affordable (by omega),by simpa [render] using he⟩

end Seaweed.Cert
