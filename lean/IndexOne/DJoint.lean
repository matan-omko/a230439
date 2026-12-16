import IndexOne.TypeB
import IndexOne.TypeD
import IndexOne.JRBase
import IndexOne.Parts

/-!
The type D last-joint decomposition of a *single* signed word. The two-full-row
crossing term is kept separate. A cut in the pin tail is ineligible, so every
last-joint argument is made on the word truncated at its short endpoint.
-/
noncomputable section
namespace Seaweed.TypeD
open TypeC (parts)
open TypeB (orient orient_length orient_twice orient_path orient_start orient_irred end_rev)

private theorem shift_sum (b : Bool) (v : Word) (d : ℕ) :
    (parts b d v).sum = if 0 < (parts b 0 v).sum then d + (parts b 0 v).sum else 0 := by
  induction v generalizing d with
  | nil => simp [parts]
  | cons a v ih =>
    by_cases h : a = some b
    · simp [parts, h, Nat.add_assoc]
    · simp only [parts, h, if_false]
      rw [ih (d+1), ih (0+1)]
      split <;> split <;> omega

private theorem sum_append_pos (b : Bool) (u v : Word) (h : 0 < (parts b 0 v).sum)
    (d : ℕ) : (parts b d (u ++ v)).sum = d + u.length + (parts b 0 v).sum := by
  induction u generalizing d with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    rw [shift_sum b v d, if_pos h]
  | cons a u ih =>
    by_cases he : a = some b <;> simp only [List.cons_append, List.length_cons, parts, he,
      if_true, if_false, List.sum_cons, ih] <;> omega

theorem shortEnd_append {v : Word} (u : Word) (h : 0 < shortEnd v) :
    shortEnd (u ++ v) = u.length + shortEnd v := by
  unfold shortEnd at *
  rw [sum_append_pos true u v (by omega), sum_append_pos false u v (by omega)]
  omega

@[simp] theorem shortEnd_orient (b : Bool) (w : Word) :
    shortEnd (orient b w) = shortEnd w := by
  cases b
  · change shortEnd (swap w) = _
    simp [shortEnd, Cert.parts_swap, min_comm]
  · rfl

private theorem trim_orient (b : Bool) (w : Word) :
    Irred ((orient b w).take (shortEnd (orient b w))) ↔ Irred (w.take (shortEnd w)) := by
  rw [shortEnd_orient, ← orient_irred b (w.take _)]
  cases b <;> simp [orient,swap]

private theorem trim_append {v : Word} (u : Word) (h : 0 < shortEnd v) :
    (u ++ v).take (shortEnd (u ++ v)) = u ++ v.take (shortEnd v) := by
  rw [shortEnd_append u h, List.take_append_eq_append_take]
  simp

private theorem trim_start {b : Bool} {v : Word} (h : 0 < shortEnd v) :
    Starts b (v.take (shortEnd v)) ↔ Starts b v := by
  generalize shortEnd v = n at *
  cases n with
  | zero => omega
  | succ n => cases v <;> rfl

private theorem trim_joint {u v : Word} (h : 0 < shortEnd v) :
    Joint u (v.take (shortEnd v)) ↔ Joint u v := by
  simp only [Joint, trim_start h]

theorem last_eligible {u v x y : Word} (e : u ++ v = x ++ y)
    (j : Joint u v) (k : Joint x y) (hv : 0 < shortEnd v) (hy : 0 < shortEnd y)
    (iv : Irred (v.take (shortEnd v))) (iy : Irred (y.take (shortEnd y))) :
    u = x ∧ v = y := by
  have h := congrArg (fun w : Word => w.take (shortEnd w)) e
  dsimp only at h
  rw [trim_append u hv, trim_append x hy] at h
  have hu := (TypeB.last_unique h ((trim_joint hv).mpr j) ((trim_joint hy).mpr k) iv iy).1
  subst x
  exact ⟨rfl, List.append_cancel_left e⟩

def Coded (s : Bool) (w : Word) :=
  Valid s w ∧ ∃ c : Packet w.length, unpack w.length c = (s,w)

def Split (T : Bool → Word → Prop) (s : Bool) (w : Word) :=
  T s w ∨ ∃ (b : Bool) (u v : Word), w = u ++ v ∧ Ends (!b) u ∧ Starts b v ∧
    Path u ∧ T s (orient b v) ∧ 0 < shortEnd v

def Good := Split Coded
def Uncoded := Split Valid

abbrev OrderedBoard (n : ℕ) := {p : Board n // Good p.1 p.2.val}
abbrev RawBoard (n : ℕ) := {p : Board n // validB p.1 p.2.val = true}

private theorem coded_iff {n : ℕ} (p : Board n) : Coded p.1 p.2.val ↔
    Valid p.1 p.2.val ∧ ∃ c : Packet n, unpack n c = (p.1,p.2.val) := by
  rcases p with ⟨s,w,rfl,_⟩
  rfl

private def prefixWord (b : Bool) (u : Word) := (orient (!b) u).reverse

private theorem join_ok {b : Bool} {u v : Word} (hu : Starts true u) (hv : Starts true v) :
    Joint (prefixWord b u) (orient b v) :=
  ⟨!b, (end_rev _ _).mpr ((orient_start (!b) u).mpr hu),
    by simpa using (orient_start b v).mpr hv⟩

abbrev Forest (n : ℕ) :=
  Terminal n ⊕
    (Bool × (Σ i : Fin (n+1), Initial i.val ×
      AtLength (fun w => Path w ∧ Starts true w) (n-i.val)))

def assemble (n : ℕ) : Forest n → OrderedBoard n
  | .inl w => ⟨w.val, .inl ((coded_iff _).mpr w.property)⟩
  | .inr (b, ⟨i,v,u⟩) =>
    ⟨⟨v.val.val.1, prefixWord b u.val ++ orient b v.val.val.2.val,
      by simp only [prefixWord, List.length_append, List.length_reverse, orient_length,
           u.property.1, v.val.val.2.property.1]; omega, trivial⟩,
      .inr ⟨b, prefixWord b u.val, orient b v.val.val.2.val, rfl,
        (end_rev _ _).mpr ((orient_start (!b) u.val).mpr u.property.2.2),
        (orient_start b _).mpr v.property.2,
        (path_reverse _).mpr ((orient_path (!b) _).mpr u.property.2.1),
        by rw [orient_twice]; exact (coded_iff _).mpr v.val.property,
        by rw [shortEnd_orient]; exact v.property.1⟩⟩


private theorem trim_terminal {n : ℕ} (b : Bool) (v : Initial n) :
    Irred ((orient b v.val.val.2.val).take (shortEnd (orient b v.val.val.2.val))) :=
  (trim_orient _ _).mpr v.val.property.1.2

private theorem no_trim_split {u v : Word} (j : Joint u v) (hv : 0 < shortEnd v) :
    ¬ Irred ((u ++ v).take (shortEnd (u ++ v))) := by
  intro hi
  exact hi _ _ (trim_append u hv) ((trim_joint hv).mpr j)

theorem assemble_bijective (n : ℕ) : Function.Bijective (assemble n) := by
  constructor
  · intro p q h
    have e := congrArg (fun a : OrderedBoard n => a.val.2.val) h
    have ef := congrArg (fun a : OrderedBoard n => a.val.1) h
    rcases p with w | ⟨b,i,v,u⟩ <;> rcases q with z | ⟨c,k,y,x⟩ <;>
      dsimp only [assemble] at e ef
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext ef (Subtype.ext e)))
    · have hi := w.property.1.2
      rw [e] at hi
      exact (no_trim_split (join_ok (b := c) x.property.2.2 y.property.2)
        (by rw [shortEnd_orient]; exact y.property.1) hi).elim
    · have hi := z.property.1.2
      rw [← e] at hi
      exact (no_trim_split (join_ok (b := b) u.property.2.2 v.property.2)
        (by rw [shortEnd_orient]; exact v.property.1) hi).elim
    · obtain ⟨eu,ev⟩ := last_eligible e
        (join_ok u.property.2.2 v.property.2) (join_ok x.property.2.2 y.property.2)
        (by rw [shortEnd_orient]; exact v.property.1)
        (by rw [shortEnd_orient]; exact y.property.1)
        (trim_terminal b v) (trim_terminal c y)
      have eb : b = c := by
        have hb := (orient_start b _).mpr v.property.2
        rw [ev] at hb
        have hc := (orient_start c _).mpr y.property.2
        exact Option.some.inj (Option.some.inj (hb.symm.trans hc))
      subst c
      have ey : v.val.val.2.val = y.val.val.2.val :=
        by simpa only [orient_twice] using congrArg (orient b) ev
      have ex : u.val = x.val := by
        simpa only [prefixWord, orient_twice, List.reverse_reverse] using
          congrArg (fun a : Word => orient (!b) a.reverse) eu
      have ei : i = k := Fin.ext (v.val.val.2.property.1.symm.trans
        ((congrArg List.length ey).trans y.val.val.2.property.1))
      subst k
      have hv : v = y := Subtype.ext (Subtype.ext (Prod.ext ef (Subtype.ext ey)))
      have hu : u = x := Subtype.ext ex
      subst y x
      rfl
  · rintro ⟨⟨s,w,hn,_⟩,hw⟩
    change Good s w at hw
    rcases hw with h | ⟨b,u,v,rfl,he,hs,hp,ht,hm⟩
    · exact ⟨.inl ⟨⟨s,w,hn,trivial⟩, (coded_iff _).mp h⟩,rfl⟩
    · rw [List.length_append] at hn
      have hstart (a : Bool) (z : Word) (h : Starts a z) : Starts true (orient a z) :=
        (orient_start a (orient a z)).mp (by rw [orient_twice]; exact h)
      let y : Board v.length := ⟨s,orient b v,orient_length _ _,trivial⟩
      let t : Terminal v.length := ⟨y,(coded_iff y).mp ht⟩
      let k : Initial v.length := ⟨t,by change 0 < shortEnd (orient b v); rwa [shortEnd_orient],
        hstart _ _ hs⟩
      refine ⟨.inr (b, ⟨⟨v.length,by omega⟩,k,
        ⟨orient (!b) u.reverse, by simp only [orient_length, List.length_reverse]; omega,
          (orient_path (!b) u.reverse).mpr ((path_reverse u).mpr hp),
          hstart (!b) u.reverse (by simpa [Starts, Ends] using he)⟩⟩), ?_⟩
      apply Subtype.ext
      refine Prod.ext rfl (Subtype.ext ?_)
      change prefixWord b (orient (!b) u.reverse) ++ orient b (orient b v) = u ++ v
      simp only [prefixWord, orient_twice, List.reverse_reverse]

theorem board_count (n : ℕ) :
    ordered n = Nat.card (Crossing n) + Nat.card (OrderedBoard n) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (assemble_bijective n))]
  unfold ordered Normal Forest
  simp only [Nat.card_sum, add_assoc]

def CodeComplete : Prop :=
  ∀ (s : Bool) (w : Word), Valid s w → ∃ c : Packet w.length, unpack w.length c = (s,w)

theorem uncoded_eq (hcode : CodeComplete) : Good = Uncoded := by
  have h : Coded = Valid :=
    funext fun s => funext fun w => propext ⟨And.left,fun hv => ⟨hv,hcode s w hv⟩⟩
  unfold Good Uncoded
  rw [h]


/- The suffix reconstruction preserves the full row, the tail length, and
the last-block test controlling the extra sign. -/

private theorem sum_append_le (b : Bool) (u v : Word) (d : ℕ) :
    (parts b d (u ++ v)).sum ≤ d + u.length + (parts b 0 v).sum := by
  induction u generalizing d with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    rw [shift_sum b v d]
    split <;> omega
  | cons a u ih =>
    by_cases he : a = some b <;> simp only [List.cons_append, List.length_cons, parts, he,
      if_true, if_false, List.sum_cons] <;> specialize ih (if a = some b then 0 else d+1) <;>
      simp [he] at ih <;> omega

theorem shortEnd_le (w : Word) : shortEnd w ≤ w.length := by
  have h := sum_append_le true w [] 0
  simp [parts] at h
  exact (min_le_left _ _).trans h

private theorem shortEnd_pos {u v : Word} (h : u.length < shortEnd (u ++ v)) :
    0 < shortEnd v := by
  unfold shortEnd at *
  have hh := sum_append_le true u v 0
  have hk := sum_append_le false u v 0
  omega

private theorem shifted_last (b : Bool) (v : Word) (d e : ℕ)
    (hf : (parts b 0 v).sum = v.length) (hv : 0 < v.length)
    (hd : 2 ≤ v.length ∨ (d = 0 ↔ e = 0)) :
    (parts b d v).getLast? = some 1 ↔ (parts b e v).getLast? = some 1 := by
  induction v generalizing d e with
  | nil => simp at hv
  | cons a v ih =>
    rw [List.length_cons] at hf hv hd
    by_cases he : a = some b
    · simp only [parts,he,if_true,List.sum_cons] at hf ⊢
      by_cases hn : parts b 0 v = []
      · rw [hn, List.sum_nil] at hf
        simp [hn]
        omega
      · cases h : parts b 0 v with
        | nil => contradiction
        | cons => simp
    · simp only [parts,he,if_false] at hf ⊢
      rw [shift_sum] at hf
      split at hf <;> [exact ih (d+1) (e+1) (by omega) (by omega) (by omega); omega]

private theorem last_append (b : Bool) (u v : Word) (d : ℕ)
    (hf : (parts b 0 v).sum = v.length) (hv : 2 ≤ v.length) :
    (parts b d (u ++ v)).getLast? = some 1 ↔ (parts b 0 v).getLast? = some 1 := by
  induction u generalizing d with
  | nil => exact shifted_last b v d 0 hf (by omega) (.inl hv)
  | cons a u ih =>
    by_cases he : a = some b
    · have hn : parts b 0 (u ++ v) ≠ [] := by
        intro hn
        have h := sum_append_pos b u v (by omega) 0
        rw [hn,List.sum_nil] at h
        omega
      simp only [List.cons_append,parts,he,if_true]
      rw [← ih 0]
      cases eq : parts b 0 (u ++ v) with
      | nil => contradiction
      | cons => simp
    · simp only [List.cons_append,parts,he,if_false]
      exact ih (d+1)

def admissibleSign (s : Bool) (w : Word) :=
  ∀ b : Bool, (parts b 0 w).sum = w.length → s = true → (parts b 0 w).getLast? ≠ some 1

theorem valid_iff (s : Bool) (w : Word) :
    validB s w = true ↔
      max (parts true 0 w).sum (parts false 0 w).sum = w.length ∧
      2 ≤ w.length - shortEnd w ∧ admissibleSign s w ∧
      reduce (w.length - shortEnd w) w.length (parts true 0 w) (parts false 0 w) = true := by
  simp only [validB,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true,
    Bool.not_eq_true',bne_iff_ne]
  unfold admissibleSign
  constructor
  · rintro ⟨⟨⟨h,k⟩,q⟩,p⟩
    refine ⟨h,k,?_,p⟩
    intro b hb hs
    rcases q with q | q
    · simp [hs] at q
    · unfold shortEnd at k
      cases b
      · have hn : (parts true 0 w).sum ≠ w.length := by omega
        simpa [hn] using q
      · simpa [hb] using q
  · rintro ⟨h,k,q,p⟩
    refine ⟨⟨⟨h,k⟩,?_⟩,p⟩
    cases s
    · exact .inl rfl
    · right
      split
      · exact q true (by assumption) rfl
      · exact q false (by omega) rfl

theorem valid_orient (s b : Bool) (v : Word) :
    validB s (orient b v) = true ↔ validB s v = true := by
  rw [valid_iff, valid_iff, orient_length, shortEnd_orient]
  cases b
  · change (_ ∧ _ ∧ admissibleSign s (swap v) ∧ _) ↔ _
    have he : admissibleSign s (swap v) ↔ admissibleSign s v := by
      have hl : (swap v).length = v.length := by simp [swap]
      constructor <;> intro h c <;> specialize h (!c) <;> simpa only [Cert.parts_swap,hl,Bool.not_not] using h
    simp only [he, show orient false v = swap v from rfl, Cert.parts_swap, Bool.not_false,
      Bool.not_true, max_comm (parts false 0 v).sum, JR.D_swap _ _ (parts false 0 v)]
  · rfl


/-- Reduction identity for any eligible prefix. -/
def DJointLaw : Prop :=
  ∀ {u v : Word}, Joint u v → ∀ t : ℕ,
    reduce t (u++v).length (parts true 0 (u++v)) (parts false 0 (u++v)) = true ↔
      Path u ∧ reduce t v.length (parts true 0 v) (parts false 0 v) = true

theorem valid_append (hj : DJointLaw) {s : Bool} {u v : Word}
    (j : Joint u v) (hm : 0 < shortEnd v) :
    validB s (u ++ v) = true ↔ Path u ∧ validB s v = true := by
  have hpos (b : Bool) : 0 < (parts b 0 v).sum := by
    unfold shortEnd at hm
    cases b <;> omega
  have add (b : Bool) :
      (parts b 0 (u ++ v)).sum = u.length + (parts b 0 v).sum :=
    by simpa using sum_append_pos b u v (hpos b) 0
  have hfull (b : Bool) :
      (parts b 0 (u ++ v)).sum = (u ++ v).length ↔ (parts b 0 v).sum = v.length :=
    by rw [add,List.length_append]; omega
  have ht : (u ++ v).length - shortEnd (u ++ v) = v.length - shortEnd v := by
    rw [shortEnd_append u hm,List.length_append]
    omega
  have hmax : max (parts true 0 (u ++ v)).sum (parts false 0 (u ++ v)).sum =
      (u ++ v).length ↔ max (parts true 0 v).sum (parts false 0 v).sum = v.length := by
    rw [add,add,List.length_append]
    omega
  rw [valid_iff, valid_iff, ht, hmax, hj j]
  constructor
  · rintro ⟨h,k,l,hp,r⟩
    refine ⟨hp,h,k,?_,r⟩
    intro b hb hs e
    exact l b ((hfull b).mpr hb) hs ((last_append b u v 0 hb (by omega)).mpr e)
  · rintro ⟨hp,h,k,l,r⟩
    refine ⟨h,k,?_,hp,r⟩
    intro b hb hs e
    have e' := (hfull b).mp hb
    exact l b e' hs ((last_append b u v 0 e' (by omega)).mp e)

private theorem joint_rev {u v : Word} (h : Joint u v) : Joint v.reverse u.reverse := by
  obtain ⟨b, hu, hv⟩ := h
  exact ⟨!b, (end_rev _ _).mpr hv, by simpa [Starts, Ends] using hu⟩

private theorem exists_last (w : Word) (h : ¬ Irred (w.take (shortEnd w))) :
    ∃ u v : Word, w = u ++ v ∧ Joint u v ∧ 0 < shortEnd v ∧ Irred (v.take (shortEnd v)) := by
  obtain ⟨a,b,he,hi,hj⟩ := FirstJoint.exists_split (w.take (shortEnd w)).reverse
    (fun hs => h ((FirstJoint.irreducible_reverse _).mp hs))
  have hrev : w.take (shortEnd w) = b.reverse ++ a.reverse := by
    simpa using congrArg List.reverse he
  let v := a.reverse ++ w.drop (shortEnd w)
  have hw : w = b.reverse ++ v := by
    unfold v
    rw [← List.append_assoc, ← hrev, List.take_append_drop]
  have ha := List.length_pos_of_ne_nil (FirstJoint.left_nonempty hj)
  have hm : shortEnd w = b.length + a.length := by
    have hlen := congrArg List.length hrev
    simpa [Nat.min_eq_left (shortEnd_le w)] using hlen
  have hv : 0 < shortEnd v := shortEnd_pos (u := b.reverse) (by
    rw [← hw, hm, List.length_reverse]; omega)
  have ht : a.reverse = v.take (shortEnd v) := by
    apply List.append_cancel_left (as := b.reverse)
    rw [← trim_append b.reverse hv, ← hw, hrev]
  exact ⟨b.reverse,v,hw,
    (FirstJoint.joint_append _ (by simpa using FirstJoint.left_nonempty hj) _).mpr
      (joint_rev hj),
    hv,ht ▸ (FirstJoint.irreducible_reverse _).mpr hi⟩

theorem uncoded_iff (hj : DJointLaw) (s : Bool) (w : Word) :
    Uncoded s w ↔ validB s w = true := by
  constructor
  · rintro (h | ⟨b,u,v,rfl,he,hs,hp,ht,hm⟩)
    · exact h.1
    · have j : Joint u v := ⟨!b,he,by simpa⟩
      exact (valid_append hj j hm).mpr ⟨hp,(valid_orient s b v).mp ht.1⟩
  · intro h
    by_cases hi : Irred (w.take (shortEnd w))
    · exact .inl ⟨h,hi⟩
    obtain ⟨u,v,rfl,j,hm,hv⟩ := exists_last w hi
    obtain ⟨hu,hr⟩ := (valid_append hj j hm).mp h
    obtain ⟨b,he,hs⟩ := j
    exact .inr ⟨!b,u,v,rfl,by simpa,hs,hu,
      ⟨(valid_orient s (!b) v).mpr hr,(trim_orient _ _).mpr hv⟩,hm⟩

theorem raw_board_count (hcode : CodeComplete) (hj : DJointLaw) (n : ℕ) :
    ordered n = Nat.card (Crossing n) + Nat.card (RawBoard n) := by
  have he : Good = (fun s w => validB s w = true) := by
    rw [uncoded_eq hcode]
    exact funext fun s => funext fun w => propext (uncoded_iff hj s w)
  rw [board_count]
  unfold OrderedBoard RawBoard
  rw [he]

end Seaweed.TypeD
