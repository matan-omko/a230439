import IndexOne.Encoder
import IndexOne.Exposure
import IndexOne.Parts
import IndexOne.TailFormat
import IndexOne.DJoint
/-!
# Removing the terminal code assumptions

Work at the last cut of the shorter row. Every earlier prefix has a bound
on its number of completed odd blocks, by induction on head contraction.
The remaining tail can be printed using one blank count and a final color.
Type D may also erase up to two cuts immediately before the final letter.
-/
namespace Seaweed.Cert
open TypeC
open TypeD (shortEnd reduce)

private theorem first_color {b : Bool} {v : Word}
    (h : Ends b v) (hn : some (!b) ∉ v) :
    ∃ (k : ℕ) (m : Word), v = List.replicate k none ++ some b :: m ∧
      (∀ c : Bool, some c ∈ m → c = b) ∧ (m = [] ∨ Ends b m) := by
  induction v with
  | nil => simp [Ends] at h
  | cons a v ih =>
    simp only [List.mem_cons, not_or] at hn
    cases a with
    | none =>
      have hv : Ends b v := by cases v <;> simp_all [Ends,List.getLast?_cons]
      obtain ⟨k,m,e,hm,he⟩ := ih hv hn.2
      exact ⟨k+1,m,by rw [List.replicate_succ, List.cons_append, ← e],hm,he⟩
    | some a =>
      have ha : a = b := by cases a <;> cases b <;> simp_all
      subst a
      refine ⟨0,v,rfl,?_,?_⟩
      · intro c hc
        by_contra he
        have : c = !b := by cases c <;> cases b <;> simp_all
        exact hn.2 (this ▸ hc)
      · cases v
        · exact Or.inl rfl
        · right; simpa [Ends,List.getLast?_cons] using h

private theorem left_irred (u v : Word) (h : Irred (u ++ v)) : Irred u := by
  rintro x y rfl ⟨b,hx,hy⟩
  apply h x (y ++ v) (List.append_assoc _ _ _)
  refine ⟨b,hx,?_⟩
  cases y with
  | nil => simp [Starts] at hy
  | cons => exact hy

private theorem odds_prefix {x y : List ℕ} (hp : x <+: y) : odds x ≤ odds y := by
  obtain ⟨v,rfl⟩ := hp
  simp [odds]

private theorem prefix_code {w p : Word} {k : ℕ} {m : Word} {b : Bool}
    (he : w = (p ++ List.replicate k none) ++ some b :: m)
    (hp : p = [] ∨ ∃ c, Ends c p)
    (hir : Irred p) (hex : Exposed w) (hl : p.length = shortEnd w) :
    ∃ c : Code w.length, decode w.length c =
      (p ++ List.replicate k none) ++ some b :: List.replicate m.length (some b) := by
  have hlw : w.length = p.length+k+1+m.length := by simp [he]; omega
  have hpre : p <+: w := ⟨List.replicate k none ++ some b :: m, by rw [he,List.append_assoc]⟩
  have hpx : Exposed p := fun q hq => hex q (hq.trans hpre)
  have hbound : odds (parts true 0 p) + odds (parts false 0 p) ≤ w.length - p.length := by
    have hx := hex w (List.prefix_refl w)
    have h1 := odds_prefix (parts_prefix hpre true)
    have h2 := odds_prefix (parts_prefix hpre false)
    have h3 := parts_le true 0 w
    have h4 := parts_le false 0 w
    unfold gap at hx
    unfold shortEnd at hl
    omega
  obtain ⟨q,s,hq,hq',hs,hqs⟩ := encode_prefix hir hpx hbound hp
  rw [Nat.add_sub_of_le (show p.length ≤ w.length by omega)] at hs
  have hqle : q.length ≤ p.length := by
    have := congrArg List.length hqs
    rw [List.length_append] at this
    omega
  let f : Front q.length := ⟨q,rfl,hq,hq'⟩
  let c : Code w.length := ⟨⟨q.length,by omega⟩,f,
    ⟨s,List.mem_toFinset.mpr hs⟩,b,⟨k,by omega⟩⟩
  refine ⟨c,?_⟩
  dsimp only [decode,c,f]
  rw [hqs,show w.length - p.length - k = m.length+1 by omega,List.replicate_succ]

/-- Split at the last cut of the shorter row, with an explicit suffix. -/
private theorem divide {w : Word} {b : Bool} (hb : Ends b w) :
    ∃ (p : Word) (k : ℕ) (m : Word),
      w = (p ++ List.replicate k none) ++ some b :: m ∧
      (p = [] ∨ ∃ c, Ends c p) ∧ p.length = shortEnd w ∧
      (∀ c : Bool, some c ∈ m → c = b) ∧ (m = [] ∨ Ends b m) ∧
      ∃ z : List ℕ, z ++ parts b 0 m = parts b 0 w ∧ (parts (!b) 0 w).sum < z.sum := by
  obtain ⟨p,v,h,e,hn,hl⟩ := row_split (!b) w
  have hb' := sum_ends hb
  have hs : p.length = shortEnd w := by
    unfold shortEnd
    have hle := parts_le (!b) 0 w
    cases b <;> simp at hl hb' hle <;> omega
  have hv : Ends b v := by
    rw [h] at hb
    cases v with
    | nil =>
      simp only [List.append_nil] at hb
      cases e with
      | inl ep => simp [ep,Ends] at hb
      | inr ep =>
        unfold Ends at hb ep
        rw [hb] at ep
        cases b <;> simp at ep
    | cons a v => simpa [Ends,List.getLast?_append,List.getLast?_cons] using hb
  obtain ⟨k,m,hv',hm,hm'⟩ := first_color hv hn
  have he : w = (p ++ List.replicate k none) ++ some b :: m := by rw [h,hv',List.append_assoc]
  refine ⟨p,k,m,he,e.imp_right (fun h => ⟨_,h⟩),hs,hm,hm',?_⟩
  let a := p ++ List.replicate k (none : Letter)
  let z := parts b 0 a ++ [a.length - (parts b 0 a).sum + 1]
  refine ⟨z,?_,?_⟩
  · rw [he,parts_ended]
    simp [z,a]
  · have hx := parts_le b 0 a
    have ha : a.length = p.length + k := by simp [a]
    simp only [z,List.sum_append,List.sum_singleton]
    omega


theorem c_complete (w : Word) (hir : Irred w) (hf : ∃ b, Ends b w)
    (hr : accepts w.length (parts true 0 w) (parts false 0 w) = true) :
    ∃ c : Code w.length, decode w.length c = w := by
  obtain ⟨b,hb⟩ := hf
  obtain ⟨p,k,m,he,hp,hl,hm,hm',z,ez,hz⟩ := divide hb
  have hex : Exposed w := fun _ h =>
    c_exposure hr (parts_prefix h true) (parts_prefix h false)
  have hip : Irred p := by
    rw [he] at hir
    exact left_irred _ _ (left_irred _ _ hir)
  have h : accepts w.length (parts b 0 w) (parts (!b) 0 w) = true := by
    cases b
    · exact c_swap hr
    · exact hr
  have hs := c_format hm hm' (c_tail h z _ ez hz)
  obtain ⟨c,hc⟩ := prefix_code he hp hip hex hl
  exact ⟨c,hc.trans ((congrArg (fun a => (p ++ List.replicate k none) ++ some b :: a)
    hs.symm).trans he.symm)⟩

theorem d_complete : TypeD.CodeComplete := by
  intro s w hv
  obtain ⟨hv,hi⟩ := hv
  simp only [TypeD.validB, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hfull,hd⟩,_⟩,hr⟩ := hv
  have hw : w ≠ [] := by
    intro h
    subst w
    simp at hd
  have h : ∃ b, Ends b w := by
    rcases max_choice (parts true 0 w).sum (parts false 0 w).sum with e | e
    · exact ⟨true,(live_prefix (e.symm.trans hfull)).resolve_left hw⟩
    · exact ⟨false,(live_prefix (e.symm.trans hfull)).resolve_left hw⟩
  obtain ⟨b,hb⟩ := h
  obtain ⟨p,k,m,he,hp,hl,hm,hm',z,ez,hz⟩ := divide hb
  have hex : Exposed w := fun _ h =>
    d_exposure hr (parts_prefix h true) (parts_prefix h false)
  have hip : Irred p := by
    rw [← hl,he,List.append_assoc,List.take_left] at hi
    exact hi
  have hs : reduce (w.length - shortEnd w) w.length
      (parts b 0 w) (parts (!b) 0 w) = true := by
    cases b
    · exact d_swap hr
    · exact hr
  obtain ⟨i,hi'⟩ := d_format (a := p ++ List.replicate k none) hm hm' (d_tail hs z _ ez hz)
  obtain ⟨c,hc⟩ := prefix_code he hp hip hex hl
  refine ⟨⟨s,i,c⟩,?_⟩
  change (s, TypeD.restore i (decode w.length c)) = (s,w)
  rw [hc,hi',← he]

end Seaweed.Cert
