import IndexOne.DCross
import IndexOne.PinForest

/-!
# Halving the even rows

An earlier cut at an odd vertex leaves an odd prefix sum and so an
incomplete matching. Saturating the two edge counts is equivalent to
two aligned rows with nonsingleton final parts. For these, erasing the
odd positions divides the part lengths by two.
-/
namespace Seaweed.TypeD
open CutPair (Columns)
open Cert (edges edges_odds odds sum_ends)
open RootBits (blocks bitWord cut_prefix)

def doubleBits : List Bool → List Bool
  | [] => []
  | a :: u => false :: a :: doubleBits u

theorem double_map (f : Bool × Bool → Bool) (hf : f (false,false) = false)
    (u : Columns) : (doubleCols u).map f = doubleBits (u.map f) := by
  induction u with
  | nil => rfl
  | cons p u ih => simp [doubleCols,doubleBits,hf,ih]

theorem doubleBits_append (u v : List Bool) :
    doubleBits (u ++ v) = doubleBits u ++ doubleBits v := by
  induction u with
  | nil => rfl
  | cons p u ih => simp [doubleBits, ih]

theorem blocks_double (u : List Bool) :
    blocks (doubleBits u) = (blocks u).map (2 * ·) := by
  suffices ∀ j, TypeC.parts true (2*j) (bitWord (doubleBits u)) =
      (TypeC.parts true j (bitWord u)).map (2 * ·) from this 0
  induction u with
  | nil => intro j; rfl
  | cons a u ih =>
    intro j
    have h₀ := ih 0
    have h₁ := ih (j+1)
    simp only [bitWord, Nat.mul_add, Nat.mul_one, Nat.mul_zero] at h₀ h₁
    cases a <;> simp [bitWord,doubleBits,TypeC.parts,h₀,h₁,Nat.mul_add, Nat.add_assoc]

theorem doubled_blocks (f : Bool × Bool → Bool) (hf : f (false,false) = false)
    {u : Columns} (h : Aligned u) :
    blocks (u.map f ++ [false,true]) =
      (blocks ((halve u).map f ++ [true])).map (2 * ·) := by
  rw [← blocks_double,doubleBits_append,← double_map f hf, double_halve h]
  rfl

theorem full_sum (u : List Bool) (b : Bool) :
    (blocks (u ++ [b,true])).sum = u.length + 2 := by
  have he : Ends true (bitWord (u ++ [b,true])) := by simp [Ends,bitWord]
  unfold blocks
  rw [sum_ends he]
  simp [bitWord]

private theorem odds_mono {x y : List ℕ} (h : x <+: y) : odds x ≤ odds y := by
  obtain ⟨z,rfl⟩ := h
  simp [odds]

private theorem no_odd_cut (u v : List Bool) (h : odds (blocks (u ++ true :: v)) = 0) :
    u.length % 2 = 1 := by
  obtain ⟨p,hp,e⟩ := cut_prefix u v
  have := odds_mono hp
  have := edges_odds p
  omega

private theorem even_row (u : List Bool) (a : Bool)
    (h : odds (blocks (u ++ [a,true])) = 0) :
    a = false ∧ u.length % 2 = 0 ∧
      ∀ v w x, u = v ++ x :: w → v.length % 2 = 0 → x = false := by
  have hs := full_sum u a
  have hg := edges_odds (blocks (u ++ [a,true]))
  refine ⟨?_, by omega, ?_⟩
  · cases a
    · rfl
    have := no_odd_cut u [true] h
    omega
  · rintro v w (_|_) rfl hv
    · rfl
    rw [List.append_assoc,List.cons_append] at h
    have := no_odd_cut _ _ h
    omega

private theorem align_aux (u : Columns) (h : u.length % 2 = 0)
    (h₀ : ∀ v w a, u = v ++ a :: w → v.length % 2 = 0 → a = (false,false)) :
    Aligned u := by
  induction u using halve.induct with
  | case1 => trivial
  | case2 => simp at h
  | case3 a b u ih =>
    refine ⟨h₀ [] _ _ rfl rfl, ih ?_ ?_⟩
    · simp only [List.length_cons] at h; omega
    · rintro v w p rfl hv
      apply h₀ (a::b::v) w p rfl
      simp only [List.length_cons]
      omega

private theorem odds_twice (xs : List ℕ) : odds (xs.map (2 * ·)) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [odds] at ih ⊢; exact ih

theorem full_size_iff (u : Columns) (a b : Bool) :
    edges (blocks (u.map Prod.fst ++ [a,true])) +
      edges (blocks (u.map Prod.snd ++ [b,true])) = u.length + 2 ↔
    a = false ∧ b = false ∧ Aligned u := by
  have hx := edges_odds (blocks (u.map Prod.fst ++ [a,true]))
  have hy := edges_odds (blocks (u.map Prod.snd ++ [b,true]))
  rw [full_sum,List.length_map] at hx hy
  constructor
  · intro h
    obtain ⟨ha,hh,h₁⟩ := even_row (u.map Prod.fst) a (by omega)
    obtain ⟨hb,_,h₂⟩ := even_row (u.map Prod.snd) b (by omega)
    rw [List.length_map] at hh
    refine ⟨ha,hb,align_aux u hh ?_⟩
    rintro v w p rfl hv
    refine Prod.ext (h₁ (v.map Prod.fst) (w.map Prod.fst) p.1 ?_ ?_)
      (h₂ (v.map Prod.snd) (w.map Prod.snd) p.2 ?_ ?_) <;> simp [hv]
  · rintro ⟨rfl,rfl,h⟩
    rw [doubled_blocks Prod.fst rfl h, odds_twice] at hx
    rw [doubled_blocks Prod.snd rfl h, odds_twice] at hy
    rw [doubled_blocks Prod.fst rfl h,doubled_blocks Prod.snd rfl h]
    omega

end Seaweed.TypeD
