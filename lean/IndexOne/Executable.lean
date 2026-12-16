import IndexOne.MaskBridge
import IndexOne.RootCounts

/-!
# Executable tests on root indicators

All three decision procedures run directly on two functions from Fin n to
Bool. A true bit is a cut or omitted root. In type A and the halved type D
crossing, the forward orbit of vertex zero needs only the first n+1 visits.
The Boolean tests use finite iteration and head reduction. The enumeration
checks all 4^r input pairs and is intended as a reference implementation.

Examples after importing this file and opening Seaweed

```lean
#eval Exec.test .D 2 (![true,false], ![false,true])
#eval (List.range 6).map fun r => (r, Exec.total .A r, Exec.total .B r, Exec.total .D r)
```
-/

namespace Seaweed.Exec
open Function CutPair RootBits

/-- List the first k visits, including the starting point. -/
def visits {α : Type} (f : α → α) : ℕ → α → List α
  | 0, _ => []
  | n+1, x => x :: visits f n (f x)

theorem mem_visits {α : Type} (f : α → α) (n : ℕ) (x y : α) :
    y ∈ visits f n x ↔ ∃ k < n, f^[k] x = y := by
  induction n generalizing x with
  | zero => simp [visits]
  | succ n ih =>
    rw [visits,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨k,hk,he⟩)
      · exact ⟨0,by omega,rfl⟩
      · exact ⟨k+1,by omega,by rw [iterate_succ_apply,he]⟩
    · rintro ⟨_|k,hk,he⟩
      · exact .inl he.symm
      · exact .inr ⟨k,by omega,by rwa [iterate_succ_apply] at he⟩

theorem finite_orbit {n : ℕ} (f : Fin n → Fin n) (z : Fin n) (hf : Injective f) :
    (List.finRange n).all (fun i => (visits f n z).contains i) = true ↔
      ∀ i j, ∃ k : ℕ, f^[k] i = j := by
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, List.contains_iff_mem,
    mem_visits]
  have hp := minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts z)
  have hle : minimalPeriod f z ≤ n := by simpa using
    (minimalPeriod_le_card (f := f) (x := z))
  constructor
  · intro h i j
    obtain ⟨a,_,ha⟩ := h i
    obtain ⟨b,_,hb⟩ := h j
    let k := a % minimalPeriod f z
    have he : f^[k] z = i := iterate_mod_minimalPeriod_eq.trans ha
    have hk : k < minimalPeriod f z := Nat.mod_lt _ hp
    refine ⟨b + (minimalPeriod f z - k),?_⟩
    rw [← he, ← iterate_add_apply, Nat.add_assoc, Nat.sub_add_cancel hk.le,
      iterate_add_minimalPeriod_eq,hb]
  · intro h i
    obtain ⟨k,hk⟩ := h z i
    exact ⟨k % minimalPeriod f z, (Nat.mod_lt _ hp).trans_le hle,
      iterate_mod_minimalPeriod_eq.trans hk⟩

/-- Type A at rank n has n+1 vertices. -/
def a (n : ℕ) (p : TypeB.Pair n) : Bool :=
  let f := MaskBridge.row (n := n+1) p.1 ∘ MaskBridge.row (n := n+1) p.2
  let seen := visits f (n+1) 0
  (List.finRange (n+1)).all fun i => seen.contains i

theorem a_iff (n : ℕ) (p : TypeB.Pair n) :
    a n p = true ↔ IndexOne (n := n+1) p.1 p.2 := by
  rw [MaskBridge.orbit]
  exact finite_orbit _ 0 ((MaskBridge.row_involutive (n := n+1) p.1).injective.comp
    (MaskBridge.row_involutive (n := n+1) p.2).injective)

/-- Read both rows independently before the B/C head reduction. -/
def bc (n : ℕ) (p : TypeB.Pair n) : Bool :=
  let x := blocks (List.ofFn p.1)
  let y := blocks (List.ofFn p.2)
  (max x.sum y.sum == n) && TypeC.accepts n x y

theorem bc_iff (n : ℕ) (p : TypeB.Pair n) :
    bc n p = true ↔ RootBits.Test n p := by
  simp [bc,RootBits.Test]

/-- The crossing case reuses the type A test on the halved diagram. -/
def transitive (z : Columns) : Bool :=
  a z.length ((columns z.length).symm ⟨z,rfl⟩)

theorem transitive_iff (z : Columns) : transitive z = true ↔ Trans z := by
  rw [transitive,a_iff,index_iff,Equiv.apply_symm_apply]

def aligned : Columns → Bool
  | [] => true
  | [_] => false
  | a :: _ :: u => (a == (false,false)) && aligned u

theorem aligned_iff (z : Columns) : aligned z = true ↔ TypeD.Aligned z := by
  induction z using aligned.induct with
  | case1 | case2 => simp [aligned,TypeD.Aligned]
  | case3 a b u ih => simp [aligned,TypeD.Aligned,ih]

def crossing (n : ℕ) (p : TypeB.Pair n) : Bool :=
  let z := (columns n p).val
  let u := z.take (z.length - 2)
  ([false,true].any fun b => z == u ++ [(b,!b),(!b,b)]) &&
    aligned u && transitive (TypeD.halve u)

theorem crossing_iff (n : ℕ) (p : TypeB.Pair n) :
    crossing n p = true ↔ TypeD.Cross n p := by
  simp only [crossing,TypeD.Cross,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,
    aligned_iff,transitive_iff]
  constructor
  · rintro ⟨⟨⟨b,_,he⟩,ha⟩,ht⟩
    exact ⟨_,b,he,ha,ht⟩
  · rintro ⟨u,b,he,ha,ht⟩
    have hu : (columns n p).val.take ((columns n p).val.length - 2) = u := by
      rw [he,List.length_append]
      simp
    rw [hu]
    exact ⟨⟨⟨b,by cases b <;> simp,he⟩,ha⟩,ht⟩

/-- The noncrossing case normalizes the fork before testing the tail. -/
def single (n : ℕ) (p : TypeB.Pair n) : Bool :=
  let z := TypeD.normalize (columns n p).val
  let x := blocks (z.map Prod.fst)
  let y := blocks (z.map Prod.snd)
  let t := n - min x.sum y.sum
  (max x.sum y.sum == n) && decide (2 ≤ t) && TypeD.reduce t n x y

theorem single_iff (n : ℕ) (p : TypeB.Pair n) :
    single n p = true ↔ TypeD.Single n p := by
  simp [single,TypeD.Single,and_assoc]

def d (n : ℕ) (p : TypeB.Pair n) : Bool :=
  crossing n p || single n p

theorem d_iff (n : ℕ) (p : TypeB.Pair n) :
    d n p = true ↔ TypeD.RootTest n p := by
  rw [d,Bool.or_eq_true,crossing_iff,single_iff,TypeD.RootTest]

/-- Reference enumeration of all 4^n ordered pairs of omitted-root sets. -/
def count (n : ℕ) (f : TypeB.Pair n → Bool) : ℕ :=
  (Finset.univ.filter fun p => f p = true).card

theorem count_card (n : ℕ) (f : TypeB.Pair n → Bool) {P : TypeB.Pair n → Prop}
    (h : ∀ p, f p = true ↔ P p) : count n f = Nat.card {p // P p} := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold count
  congr 1
  exact Finset.filter_congr (fun p _ => h p)

theorem count_a (n : ℕ) : count n (a n) = indexOnePairs (n+1) :=
  count_card n _ (a_iff n)

theorem count_bc (n : ℕ) : count n (bc n) = RootBits.ordered n :=
  count_card n _ (bc_iff n)

theorem count_d (n : ℕ) : count n (d n) = TypeD.ordered n :=
  (count_card n _ (d_iff n)).trans (TypeD.rootPairs_eq n)

/-- Uniform Boolean test on the original two indicator rows. -/
def test : (X : Family) → (r : ℕ) → Family.Pair r → Bool
  | .A => a
  | .B | .C => bc
  | .D => d

theorem test_iff (X : Family) (r : ℕ) (p : Family.Pair r) :
    test X r p = true ↔ X.test r p := by
  cases X with
  | A => exact a_iff r p
  | B | C => exact bc_iff r p
  | D => exact d_iff r p

def decision (X : Family) (r : ℕ) (p : Family.Pair r) : Decidable (X.test r p) :=
  decidable_of_iff (test X r p = true) (test_iff X r p)

def total (X : Family) (r : ℕ) : ℕ := count r (test X r)

theorem total_eq (X : Family) : total X = X.rootCount :=
  funext fun r => count_card r _ (test_iff X r)

theorem total_model (X : Family) : total X = X.model.ordered :=
  (total_eq X).trans X.roots_eq

theorem unified : Family.uniform total := by
  rw [show total = Family.rootCount from funext total_eq]
  exact Family.roots_unified

end Seaweed.Exec
