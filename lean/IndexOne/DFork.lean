import IndexOne.DJoint
import IndexOne.RootBits

/-!
# From the signed board to actual fork indicators in type D

An omitted simple root gives a true bit. At a fork a row is short exactly
when neither of its two bits is true. In a pair with one short row, the
sign is determined by the last column being empty. In that case one
interchanges the final two columns to put the cut of the full row at n.

The definition Single starts directly from the two lists of root bits.
Its test uses neither an input sign nor a choice of joint or certificate.
-/
namespace Seaweed.TypeD
open TypeC (parts)
open CutPair (encode decode Columns columns)
open RootBits (blocks)
open Cert (parts_append parts_le sum_ends)

private def swapFirst : Columns → Columns
  | x :: y :: u => y :: x :: u
  | u => u

def forkChange (s : Bool) (z : Columns) : Columns :=
  if s then (swapFirst z.reverse).reverse else z

def forkSign (z : Columns) : Bool := z.getLast? == some (false,false)

def normalize (z : Columns) := forkChange (forkSign z) z

def Single (n : ℕ) (p : TypeB.Pair n) : Prop :=
  let z := normalize (columns n p).val
  let x := blocks (z.map Prod.fst)
  let y := blocks (z.map Prod.snd)
  let t := n - min x.sum y.sum
  max x.sum y.sum = n ∧ 2 ≤ t ∧ reduce t n x y = true

@[simp] theorem change_length (s : Bool) (z : Columns) :
    (forkChange s z).length = z.length := by
  have h (u : Columns) : (swapFirst u).length = u.length := by
    match u with
    | x :: y :: xs => rfl
    | [x] => rfl
    | [] => rfl
  cases s <;> simp [forkChange,h]

@[simp] theorem normalize_length (z : Columns) : (normalize z).length = z.length :=
  change_length _ _

@[simp] theorem change_twice (s : Bool) (z : Columns) :
    forkChange s (forkChange s z) = z := by
  have h (u : Columns) : swapFirst (swapFirst u) = u := by
    match u with
    | x :: y :: xs => rfl
    | [x] => rfl
    | [] => rfl
  cases s <;> simp [forkChange,h]

@[simp] theorem change_ends (s : Bool) (u : Columns) (a b : Bool × Bool) :
    forkChange s (u ++ [a,b]) = if s then u ++ [b,a] else u ++ [a,b] := by
  cases s <;> simp [forkChange,swapFirst]

private theorem parts_last (b : Bool) (w : Word) :
    (parts b 0 (w ++ [some b])).getLast? =
      some (w.length - (parts b 0 w).sum + 1) := by
  rw [parts_append]
  simp [parts]

private theorem shape {w : Word} (h : max (parts true 0 w).sum (parts false 0 w).sum = w.length)
    (ht : 2 ≤ w.length - shortEnd w) :
    ∃ u : Word, ∃ b : Bool, w = u ++ [none,some b] ∨ w = u ++ [some b,some b] := by
  obtain h0 | ⟨b,hb⟩ := (RootBits.full_iff w).mp h
  · rw [h0] at ht
    simp at ht
  obtain ⟨q,rfl⟩ := List.getLast?_eq_some_iff.mp hb
  cases q using List.reverseRecOn with
  | nil => simp at ht; omega
  | append_singleton u a =>
    refine ⟨u,b,?_⟩
    cases a with
    | none => exact .inl (by simp)
    | some c =>
      by_cases he : c = b
      · exact .inr (by simp [he])
      have hf : (parts b 0 ((u ++ [some c]) ++ [some b])).sum =
          ((u ++ [some c]) ++ [some b]).length := sum_ends (by simp [Ends])
      have hg : (parts c 0 ((u ++ [some c]) ++ [some b])).sum =
          (u ++ [some c]).length := by
        rw [parts_append, List.sum_append]
        have hc : (parts c 0 (u ++ [some c])).sum = (u ++ [some c]).length :=
          sum_ends (by simp [Ends])
        simp [parts,Ne.symm he,hc]
      unfold shortEnd at ht
      rw [List.length_append, List.length_singleton] at hf ht
      cases b <;> cases c <;> first | contradiction | omega

theorem sign_iff {w : Word} (s : Bool)
    (h : max (parts true 0 w).sum (parts false 0 w).sum = w.length)
    (ht : 2 ≤ w.length - shortEnd w) :
    forkSign (forkChange s (w.map encode)) = s ↔ admissibleSign s w := by
  obtain ⟨u,b,rfl|rfl⟩ := shape h ht
  · have hs : forkSign (forkChange s ((u ++ [none,some b]).map encode)) = s := by
      cases s <;> cases b <;> simp [forkSign,encode]
    refine iff_of_true hs ?_
    intro c hc _ he
    have e : c = b := by
      obtain he' | he' := Cert.live_prefix hc
      · simp at he'
      · simpa [Ends,eq_comm] using he'
    subst c
    rw [show u ++ [none,some b] = (u ++ [none]) ++ [some b] by simp,parts_last,
      parts_append b 0 u [none]] at he
    have hp := parts_le b 0 u
    simp [parts] at he
    omega
  · cases s with
    | false =>
      refine iff_of_true ?_ (by intro _ _ h; contradiction)
      cases b <;> simp [forkSign,encode]
    | true =>
      refine iff_of_false ?_ ?_
      · cases b <;> simp [forkSign,encode]
      · intro he
        apply he b (sum_ends (by simp [Ends])) rfl
        have hu : (parts b 0 (u ++ [some b])).sum = (u ++ [some b]).length :=
          sum_ends (by simp [Ends])
        rw [show u ++ [some b,some b] = (u ++ [some b]) ++ [some b] by simp,
          parts_last,hu,Nat.sub_self]


/-- Normalize and read the two rows. A successful run of the Euclidean
reduction excludes all common cuts in the normalized columns. -/
theorem single_iff (n : ℕ) (p : TypeB.Pair n) :
    Single n p ↔
    let z := (columns n p).val
    let w := (normalize z).map decode
    w.map encode = normalize z ∧ validB (forkSign z) w = true := by
  let z := (columns n p).val
  let w := (normalize z).map decode
  have hw : w.length = n := by
    rw [show w = (normalize z).map decode from rfl,List.length_map,normalize_length]
    exact (columns n p).property
  have htest (he : w.map encode = normalize z) :
      Single n p ↔
        max (parts true 0 w).sum (parts false 0 w).sum = w.length ∧
        2 ≤ w.length - shortEnd w ∧
        reduce (w.length - shortEnd w) w.length (parts true 0 w) (parts false 0 w) = true := by
    unfold Single
    rw [← RootBits.fst_encode,← RootBits.snd_encode,he,hw]
    unfold shortEnd
    rw [← RootBits.fst_encode,← RootBits.snd_encode,he]
  constructor
  · intro h
    have he : w.map encode = normalize z :=
      RootBits.roundtrip (RootBits.no_common _ (fun _ _ hp hq eq => Cert.d_no_common h.2.2 hp hq eq))
    obtain ⟨hf,ht,hr⟩ := (htest he).mp h
    refine ⟨he,(valid_iff _ _).mpr ⟨hf,ht,?_,hr⟩⟩
    apply (sign_iff (forkSign z) hf ht).mp
    rw [he,normalize,change_twice]
  · rintro ⟨he,h⟩
    obtain ⟨hf,ht,_,hr⟩ := (valid_iff _ _).mp h
    exact (htest he).mpr ⟨hf,ht,hr⟩

private def restoreCols (n : ℕ) (p : RawBoard n) : List.Vector (Bool × Bool) n :=
  ⟨forkChange p.val.1 (p.val.2.val.map encode),
    by rw [change_length,List.length_map,p.val.2.property.1]⟩

private theorem restoreSign (n : ℕ) (p : RawBoard n) :
    forkSign (restoreCols n p).val = p.val.1 := by
  obtain ⟨hf,ht,hs,_⟩ := (valid_iff _ _).mp p.property
  exact (sign_iff _ hf ht).mpr hs

private theorem restoreNorm (n : ℕ) (p : RawBoard n) :
    normalize (restoreCols n p).val = p.val.2.val.map encode := by
  rw [normalize,restoreSign]
  exact change_twice _ _

noncomputable def singleExpand (n : ℕ) (p : RawBoard n) :
    {q : TypeB.Pair n // Single n q} :=
  ⟨(columns n).symm (restoreCols n p), by
    rw [single_iff, Equiv.apply_symm_apply]
    dsimp only
    rw [restoreSign,restoreNorm,CutPair.decode_encode]
    exact ⟨rfl,p.property⟩⟩

theorem single_bijective (n : ℕ) : Function.Bijective (singleExpand n) := by
  constructor
  · intro p q he
    have h : (restoreCols n p).val = (restoreCols n q).val :=
      congrArg Subtype.val ((columns n).symm.injective (congrArg Subtype.val he))
    have hs : p.val.1 = q.val.1 := by rw [← restoreSign n p, ← restoreSign n q, h]
    have hn : p.val.2.val.map encode = q.val.2.val.map encode := by
      rw [← restoreNorm n p, ← restoreNorm n q, h]
    have hw : p.val.2.val = q.val.2.val :=
      (CutPair.decode_encode _).symm.trans ((congrArg (List.map decode) hn).trans
        (CutPair.decode_encode _))
    exact Subtype.ext (Prod.ext hs (Subtype.ext hw))
  · rintro ⟨p,hp⟩
    obtain ⟨he,hv⟩ := (single_iff n p).mp hp
    let z := (columns n p).val
    let w := (normalize z).map decode
    have hw : w.length = n := by
      rw [show w = (normalize z).map decode from rfl,List.length_map,normalize_length]
      exact (columns n p).property
    let q : RawBoard n := ⟨⟨forkSign z,w,hw,trivial⟩,hv⟩
    refine ⟨q,Subtype.ext ((columns n).symm_apply_eq.mpr ?_)⟩
    apply Subtype.ext
    change forkChange (forkSign z) (w.map encode) = z
    change w.map encode = normalize z at he
    rw [he,normalize,change_twice]

theorem single_card (n : ℕ) :
    Nat.card {p : TypeB.Pair n // Single n p} = Nat.card (RawBoard n) :=
  (Nat.card_congr (Equiv.ofBijective _ (single_bijective n))).symm

theorem single_fork {n : ℕ} {p : TypeB.Pair n} (h : Single n p) {u : Columns} {b : Bool} :
    (columns n p).val ≠ u ++ [(b,!b),(!b,b)] := by
  intro he
  obtain ⟨f,g,_⟩ := h
  have len : u.length + 2 = n := by
    have := (columns n p).property
    rw [he] at this
    simpa using this
  have hf (v : List Bool) (b : Bool) :
      v.length + 1 ≤ (blocks (v ++ [b,!b])).sum := by
    cases b
    · obtain ⟨a,⟨z,hz⟩,ha⟩ := RootBits.cut_prefix (v ++ [false]) []
      rw [List.append_assoc] at hz
      change v.length + 1 ≤ (blocks (v ++ [false,true])).sum
      change a ++ z = blocks (v ++ [false,true]) at hz
      rw [← hz,List.sum_append]
      simp at ha
      omega
    · obtain ⟨a,⟨z,hz⟩,ha⟩ := RootBits.cut_prefix v [false]
      change v.length + 1 ≤ (blocks (v ++ [true,false])).sum
      rw [← hz,List.sum_append]
      omega
  have hn : normalize (columns n p).val = u ++ [(b,!b),(!b,b)] := by
    rw [he]
    cases b <;> simp [normalize,forkSign,forkChange]
  rw [hn,List.map_append,List.map_append] at g
  have h1 := hf (u.map Prod.fst) b
  have h2 := hf (u.map Prod.snd) (!b)
  simp only [List.length_map, List.map_cons, List.map_nil,Bool.not_not] at h1 h2 g
  omega

end Seaweed.TypeD
