import IndexOne.Parts
import IndexOne.Exposure
import IndexOne.TypeB

/-!
# Unsplit B/C reduction on the actual root indicators

Each row is read independently. The rejection of a common omitted root
is a consequence of the reduction test. The test needs no ternary
encoding, chosen joint or terminal certificate as an input.
-/
namespace Seaweed.RootBits

open TypeC (parts accepts)
open CutPair (encode decode Columns columns)
open Cert

def bitWord (bits : List Bool) : Word :=
  bits.map fun b => if b then some true else none

/-- The successive completed blocks in one row of omitted-root indicators. -/
def blocks (bits : List Bool) := parts true 0 (bitWord bits)

def Test (n : ℕ) (p : TypeB.Pair n) : Prop :=
  let x := blocks (List.ofFn p.1)
  let y := blocks (List.ofFn p.2)
  max x.sum y.sum = n ∧ accepts n x y = true

noncomputable def ordered (n : ℕ) := Nat.card {p : TypeB.Pair n // Test n p}

def Good (w : Word) : Prop :=
  (∃ b, Ends b w) ∧ accepts w.length (parts true 0 w) (parts false 0 w) = true

theorem blocks_le (u : List Bool) : (blocks u).sum ≤ u.length := by
  simpa [blocks,bitWord] using parts_le true 0 (bitWord u)

/-- A true bit gives a prefix of the parts list with the corresponding sum. -/
theorem cut_prefix (u v : List Bool) :
    ∃ p : List ℕ, p <+: blocks (u ++ true :: v) ∧ p.sum = u.length+1 := by
  let p := bitWord (u ++ [true])
  have he : Ends true p := by simp [p, bitWord, Ends]
  have hp : p <+: bitWord (u ++ true :: v) := by
    exact ⟨bitWord v, by simp [p,bitWord]⟩
  exact ⟨_, parts_prefix hp true, by rw [sum_ends he]; simp [p,bitWord]⟩

theorem no_common (z : Columns)
    (h : ∀ ⦃p q : List ℕ⦄, p <+: blocks (z.map Prod.fst) →
      q <+: blocks (z.map Prod.snd) → p.sum = q.sum → p.sum = 0) :
    (true,true) ∉ z := by
  intro hc
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hc
  simp only [List.map_append,List.map_cons] at h
  obtain ⟨p,hp,he⟩ := cut_prefix (u.map Prod.fst) (v.map Prod.fst)
  obtain ⟨q,hq,hf⟩ := cut_prefix (u.map Prod.snd) (v.map Prod.snd)
  rw [List.length_map] at he hf
  have := h hp hq (he.trans hf.symm)
  omega

theorem roundtrip {z : Columns} (h : (true,true) ∉ z) :
    (z.map decode).map encode = z := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id z)
  rintro ⟨a,b⟩ hm
  cases a <;> cases b <;> first | rfl | exact (h hm).elim

theorem blocks_encode (b : Bool) (w : Word) :
    blocks ((w.map encode).map (if b then Prod.fst else Prod.snd)) = parts b 0 w := by
  suffices ∀ d : ℕ, parts true d
      (bitWord ((w.map encode).map (if b then Prod.fst else Prod.snd))) =
        parts b d w from this 0
  induction w with
  | nil => intro d; rfl
  | cons a w ih =>
    intro d
    simp only [List.map_cons]
    have e (x : Bool) (v : List Bool) :
        bitWord (x :: v) = (if x then some true else none) :: bitWord v := rfl
    rw [e, parts, parts]
    simp only [ih]
    cases a with
    | none => cases b <;> simp [encode]
    | some c => cases c <;> cases b <;> simp [encode]

theorem fst_encode (w : Word) :
    blocks ((w.map encode).map Prod.fst) = parts true 0 w :=
  blocks_encode true w

theorem snd_encode (w : Word) :
    blocks ((w.map encode).map Prod.snd) = parts false 0 w :=
  blocks_encode false w

theorem rows (n : ℕ) (p : TypeB.Pair n) :
    (columns n p).val.map Prod.fst = List.ofFn p.1 ∧
    (columns n p).val.map Prod.snd = List.ofFn p.2 := by
  change (List.Vector.ofFn (fun i : Fin n => (p.1 i, p.2 i))).toList.map Prod.fst = _ ∧
         (List.Vector.ofFn (fun i : Fin n => (p.1 i, p.2 i))).toList.map Prod.snd = _
  rw [List.Vector.toList_ofFn, List.map_ofFn, List.map_ofFn]
  exact ⟨rfl,rfl⟩

theorem full_iff (w : Word) :
    max (parts true 0 w).sum (parts false 0 w).sum = w.length ↔
    w = [] ∨ ∃ b, Ends b w := by
  have h₁ := parts_le true 0 w
  have h₂ := parts_le false 0 w
  constructor
  · intro h
    by_cases ha : (parts true 0 w).sum = w.length
    · exact (live_prefix ha).imp_right (fun e => ⟨_,e⟩)
    have hb : (parts false 0 w).sum = w.length := by omega
    exact (live_prefix hb).imp_right (fun e => ⟨_,e⟩)
  · rintro (rfl|⟨b,hb⟩)
    · rfl
    · have := sum_ends hb
      cases b <;> omega

theorem good_iff (w : Word) :
    Good w ↔
    max (parts true 0 w).sum (parts false 0 w).sum = w.length ∧
      accepts w.length (parts true 0 w) (parts false 0 w) = true := by
  rw [full_iff]
  exact ⟨fun h => ⟨.inr h.1,h.2⟩,by
    rintro ⟨rfl|he,h⟩
    · contradiction
    · exact ⟨he,h⟩⟩

theorem test_iff (n : ℕ) (p : TypeB.Pair n) :
    Test n p ↔
    let cols := (columns n p).val
    let w := cols.map decode
    w.map encode = cols ∧ Good w := by
  dsimp only [Test]
  obtain ⟨h₁,h₂⟩ := rows n p
  rw [← h₁, ← h₂]
  let z := (columns n p).val
  have hw : (z.map decode).length = n := by rw [List.length_map]; exact (columns n p).property
  have bridge (h : (z.map decode).map encode = z) :
      Good (z.map decode) ↔
      max (blocks (z.map Prod.fst)).sum (blocks (z.map Prod.snd)).sum = n ∧
        accepts n (blocks (z.map Prod.fst)) (blocks (z.map Prod.snd)) = true := by
    rw [good_iff, ← fst_encode, ← snd_encode, h, hw]
  constructor
  · intro h
    have ht : (z.map decode).map encode = z :=
      roundtrip (no_common z (fun _ _ hp hq he => c_no_common h.2 hp hq he))
    exact ⟨ht, (bridge ht).mpr h⟩
  · exact fun h => (bridge h.1).mp h.2

/-- All ordered indicator pairs passing the two-row Euclidean test. -/
theorem card_eq (n : ℕ) : ordered n = count Good n := by
  let e : {p : TypeB.Pair n // Test n p} ≃
      {q : List.Vector (Bool × Bool) n //
         (q.val.map decode).map encode = q.val ∧ Good (q.val.map decode)} :=
    Equiv.subtypeEquiv (columns n) (test_iff n)
  let f : AtLength Good n →
      {q : List.Vector (Bool × Bool) n //
         (q.val.map decode).map encode = q.val ∧ Good (q.val.map decode)} :=
    fun w => ⟨⟨w.val.map encode, by rw [List.length_map, w.property.1]⟩, by
      change ((w.val.map encode).map decode).map encode = w.val.map encode ∧
        Good ((w.val.map encode).map decode)
      rw [CutPair.decode_encode]
      exact ⟨rfl,w.property.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      have he' : x.val.map encode = y.val.map encode := Subtype.mk.inj (Subtype.mk.inj he)
      apply Subtype.ext
      exact (CutPair.decode_encode _).symm.trans
        ((congrArg (List.map decode) he').trans (CutPair.decode_encode _))
    · rintro ⟨⟨z,hz⟩,ht,hg⟩
      exact ⟨⟨z.map decode, by rw [List.length_map,hz], hg⟩, Subtype.ext (Subtype.ext ht)⟩
  exact Nat.card_congr (e.trans (Equiv.ofBijective f hf).symm)

end Seaweed.RootBits
