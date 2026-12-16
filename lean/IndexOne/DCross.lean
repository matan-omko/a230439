import IndexOne.RootBits
import IndexOne.TypeD

/-!
# Both rows full in type D

The two fork bits are read in Bourbaki order, with true denoting an
omitted simple root. A crossing chooses opposite fork roots. Both rows
must cut only after an even number of vertices, and the product of the
two block reversals after halving must act transitively.
-/
namespace Seaweed.TypeD
open CutPair (Columns columns Trans encode decode)

/-- Every odd-numbered position is uncut in both rows and the list
ends on an even position. -/
def Aligned : Columns → Prop
  | [] => True
  | [_] => False
  | a :: _ :: u => a = (false,false) ∧ Aligned u

/-- Read just the even positions of aligned columns. -/
def halve : Columns → Columns
  | [] | [_] => []
  | _ :: a :: u => a :: halve u

def doubleCols : Columns → Columns
  | [] => []
  | a :: u => (false,false) :: a :: doubleCols u

def Cross (n : ℕ) (p : TypeB.Pair n) : Prop :=
  ∃ (u : Columns) (b : Bool), (columns n p).val = u ++ [(b,!b),(!b,b)] ∧
    Aligned u ∧ Trans (halve u)

theorem cross_fork {n : ℕ} {p : TypeB.Pair n} (h : Cross n p) :
    ∃ (u : Columns) (b : Bool), (columns n p).val = u ++ [(b,!b),(!b,b)] := by
  obtain ⟨u,b,e,_⟩ := h
  exact ⟨u,b,e⟩

theorem aligned_double (u : Columns) : Aligned (doubleCols u) := by
  induction u with
  | nil => trivial
  | cons a u ih => exact ⟨rfl, ih⟩

theorem halve_double (u : Columns) : halve (doubleCols u) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [doubleCols,halve,ih]

theorem double_halve {u : Columns} (h : Aligned u) : doubleCols (halve u) = u := by
  induction u using halve.induct with
  | case1 => rfl
  | case2 => exact h.elim
  | case3 a b u ih =>
    rw [halve, doubleCols, ih h.2, h.1]

theorem length_double (u : Columns) : (doubleCols u).length = 2*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [doubleCols, ih]; omega

theorem length_halve {u : Columns} (h : Aligned u) : u.length = 2*(halve u).length := by
  rw [← length_double, double_halve h]

/-- Reconstruct the raw omitted-root pair, preserving the two possible
fork assignments as distinct choices. -/
def crossExpand (n : ℕ) (x : Crossing n) : {p : TypeB.Pair n // Cross n p} :=
  let b := x.1
  let u := x.2.val.map encode
  let z : List.Vector (Bool × Bool) n :=
    ⟨doubleCols u ++ [(b,!b),(!b,b)], by
      simp only [List.length_append, length_double, u, List.length_map,
        List.length_cons, List.length_nil]
      have := x.2.property.2.2
      omega⟩
  ⟨(columns n).symm z,by
    refine ⟨doubleCols u,b,?_,aligned_double _,?_⟩
    · rw [Equiv.apply_symm_apply]
    · rw [halve_double]
      exact (CutPair.trans_encode _).mpr ((transitive_iff_path _).mpr x.2.property.2.1)⟩

theorem crossExpand_cols (n : ℕ) (x : Crossing n) :
    (columns n (crossExpand n x).val).val =
      doubleCols (x.2.val.map encode) ++ [(x.1,!x.1),(!x.1,x.1)] := by
  simp [crossExpand]

theorem cross_bijective (n : ℕ) : Function.Bijective (crossExpand n) := by
  constructor
  · intro x y he
    have hh := congrArg (fun p => (columns n p.val).val) he
    dsimp only at hh
    rw [crossExpand_cols,crossExpand_cols] at hh
    obtain ⟨h₁,h₂⟩ := List.append_inj' hh rfl
    refine Prod.ext ?_ (Subtype.ext ?_)
    · have hh := congrArg Prod.fst (List.cons.inj h₂).1
      exact hh
    · simpa only [halve_double, CutPair.decode_encode] using
        congrArg (fun z => (halve z).map decode) h₁
  · rintro ⟨p,u,b,hp,hu,ht⟩
    have hn := (columns n p).property
    rw [hp, List.length_append, length_halve hu] at hn
    simp only [List.length_cons, List.length_nil] at hn
    let w := (halve u).map decode
    have hw : w.length = (halve u).length := List.length_map _
    have hr : w.map encode = halve u := CutPair.encode_decode ht
    have hf : Path w :=
      (transitive_iff_path _).mp ((CutPair.trans_encode _).mp (by rw [hr]; exact ht))
    refine ⟨⟨b,w,by omega,hf,by omega⟩,?_⟩
    apply Subtype.ext
    apply (columns n).injective
    apply Subtype.ext
    rw [crossExpand_cols]
    change doubleCols (w.map encode) ++ [(b,!b),(!b,b)] = (columns n p).val
    rw [hr,double_halve hu,hp]

theorem cross_card (n : ℕ) :
    Nat.card {p : TypeB.Pair n // Cross n p} = Nat.card (Crossing n) :=
  (Nat.card_congr (Equiv.ofBijective _ (cross_bijective n))).symm

end Seaweed.TypeD
