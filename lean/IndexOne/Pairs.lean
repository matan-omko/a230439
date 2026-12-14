import IndexOne.Link
import Mathlib.Data.Fintype.Vector

/-!
# The original counting problem

A composition is its indicator on the internal gaps, with no disjointness
assumption. The product of the two independent block reversals must act
transitively on all vertices. A common cut would trap the orbit of zero in
a proper prefix, which permits the three-letter encoding without loss.
-/

namespace Seaweed

/-- For positive n, `c i` indicates a cut after vertex `i` (vertices start at 0). -/
abbrev Composition (n : ℕ) := Fin (n - 1) → Bool

/-- Number of consecutive uncut gaps from the front of the list. -/
def gaps : List Bool → ℕ
  | [] => 0
  | true :: _ => 0
  | false :: t => gaps t + 1

/-- If a vertex has L uncut gaps immediately to its left and R to its right,
its block is [i-L,i+R], so its mirror image is i-L+R. -/
def reverseBlock (cuts : List Bool) (i : ℕ) : ℕ :=
  i - gaps (cuts.take i).reverse + gaps (cuts.drop i)

/-- The orbit condition for the product of the two reversals. -/
def IndexOne {n : ℕ} (a b : Composition n) : Prop :=
  ∀ i j : ℕ, i < n → j < n →
    ∃ k : ℕ, (reverseBlock (List.ofFn a) ∘ reverseBlock (List.ofFn b))^[k] i = j

/-- Ordered pairs of compositions whose product has only one orbit. -/
noncomputable def indexOnePairs (n : ℕ) : ℕ :=
  Nat.card {p : Composition n × Composition n // IndexOne (n := n) p.1 p.2}

namespace CutPair

abbrev Columns := List (Bool × Bool)

def Trans (w : Columns) : Prop :=
  ∀ i j : ℕ, i ≤ w.length → j ≤ w.length →
    ∃ k : ℕ, (reverseBlock (w.map Prod.fst) ∘ reverseBlock (w.map Prod.snd))^[k] i = j

/-- A closed gap stops the scan, independently of the suffix. -/
lemma gaps_bound (u v : List Bool) : gaps (u ++ true :: v) ≤ u.length := by
  induction u with
  | nil => simp [gaps]
  | cons a u ih => cases a <;> simp [gaps, ih]

lemma trapped (u v : List Bool) {i : ℕ} (hi : i ≤ u.length) :
    reverseBlock (u ++ true :: v) i ≤ u.length := by
  have hg := gaps_bound (u.drop i) v
  rw [List.length_drop] at hg
  unfold reverseBlock
  rw [List.drop_append_of_le_length hi]
  omega

theorem no_common {w : Columns} (h : Trans w) : (true, true) ∉ w := by
  intro hc
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hc
  obtain ⟨k,hk⟩ := h 0 (u.length+1) (by omega) (by simp)
  simp only [List.map_append, List.map_cons, Function.comp_def] at hk
  have hs (n : ℕ) :
      (fun i => reverseBlock (u.map Prod.fst ++ true :: v.map Prod.fst)
        (reverseBlock (u.map Prod.snd ++ true :: v.map Prod.snd) i))^[n] 0 ≤ u.length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hl := trapped (u.map Prod.snd) (v.map Prod.snd) (by simpa using ih :
        (fun i => reverseBlock (u.map Prod.fst ++ true :: v.map Prod.fst)
          (reverseBlock (u.map Prod.snd ++ true :: v.map Prod.snd) i))^[n] 0 ≤ (u.map Prod.snd).length)
      simpa using trapped (u.map Prod.fst) (v.map Prod.fst) (by
        rw [List.length_map, ← List.length_map Prod.snd]
        exact hl)
  exact Nat.not_succ_le_self _ (hk ▸ hs k)

def encode : Letter → Bool × Bool
  | none => (false, false)
  | some b => (b, !b)

def decode (c : Bool × Bool) : Letter :=
  if c.1 then some true else if c.2 then some false else none

lemma decode_encode (w : Word) : (w.map encode).map decode = w := by
  have hd : decode ∘ encode = id := by
    funext a
    cases a with
    | none => rfl
    | some b => cases b <;> rfl
  rw [List.map_map, hd, List.map_id]

lemma encode_decode {w : Columns} (h : Trans w) : (w.map decode).map encode = w := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id w)
  rintro ⟨a,b⟩ hm
  cases a <;> cases b <;> first | rfl | exact (no_common h hm).elim

lemma runs (r : Bool) (w : Word) :
    gaps (w.map ((if r then Prod.fst else Prod.snd) ∘ encode)) = run r w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | none => cases r <;> simp_all [encode, gaps, run]
    | some b => cases r <;> cases b <;> simp_all [encode, gaps, run]

lemma reversal (r : Bool) (w : Word) :
    reverseBlock ((w.map encode).map (if r then Prod.fst else Prod.snd)) = revAt r w := by
  funext i
  unfold reverseBlock revAt
  rw [List.map_map, ← List.map_take, ← List.map_drop, ← List.map_reverse, runs, runs]

lemma trans_encode (w : Word) : Trans (w.map encode) ↔ TransitiveWord w := by
  unfold Trans TransitiveWord
  rw [List.length_map, show reverseBlock ((w.map encode).map Prod.fst) = _ from reversal true w,
    show reverseBlock ((w.map encode).map Prod.snd) = _ from reversal false w]

/-- Bundle two independent cut indicators by reading the two bits in each column. -/
def columns (n : ℕ) : (Composition (n+1) × Composition (n+1)) ≃ List.Vector (Bool × Bool) n :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm.trans
    (Equiv.vectorEquivFin (Bool × Bool) n).symm

lemma index_iff (n : ℕ) (p : Composition (n+1) × Composition (n+1)) :
    IndexOne (n := n+1) p.1 p.2 ↔ Trans (columns n p).val := by
  change IndexOne (n := n+1) p.1 p.2 ↔ Trans (List.Vector.ofFn fun i : Fin n => (p.1 i, p.2 i)).toList
  rw [List.Vector.toList_ofFn]
  simp only [IndexOne, Trans, List.map_ofFn, List.length_ofFn, Nat.lt_succ_iff]
  rfl

lemma card_eq (n : ℕ) :
    indexOnePairs (n+1) = count TransitiveWord n := by
  let A := {w : List.Vector (Bool × Bool) n // Trans w.val}
  let B := {w : Word // w.length = n ∧ TransitiveWord w}
  have e : {p : Composition (n+1) × Composition (n+1) // IndexOne (n := n+1) p.1 p.2} ≃ A :=
    Equiv.subtypeEquiv (columns n) (index_iff n)
  let f : B → A := fun w => ⟨⟨w.val.map encode, by rw [List.length_map, w.property.1]⟩,
    (trans_encode w.val).mpr w.property.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      have he' : x.val.map encode = y.val.map encode := Subtype.mk.inj (Subtype.mk.inj he)
      apply Subtype.ext
      exact (decode_encode _).symm.trans ((congrArg (List.map decode) he').trans (decode_encode _))
    · rintro ⟨⟨w,hw⟩,ht⟩
      change Trans w at ht
      have hw' : (w.map decode).length = n := by rw [List.length_map, hw]
      have ht' : TransitiveWord (w.map decode) :=
        (trans_encode _).mp (by rw [encode_decode ht]; exact ht)
      exact ⟨⟨_,hw',ht'⟩, Subtype.ext (Subtype.ext (encode_decode ht))⟩
  exact Nat.card_congr (e.trans (Equiv.ofBijective f hf).symm)

end CutPair

theorem indexOnePairs_succ (n : ℕ) :
    indexOnePairs (n+1) = F n := by
  rw [CutPair.card_eq, show TransitiveWord = Path from funext fun w => propext (transitive_iff_path w)]
  rfl

end Seaweed
