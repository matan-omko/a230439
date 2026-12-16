import IndexOne.CascadeIncidence
import IndexOne.RootBits
/-!
# Omitted simple roots as signed incidence rows

Bits are in Bourbaki order. In B and C the terminal Levi factor spans
all the uncompleted coordinates. In D a row omitting only the minus fork
has a sign change at the final coordinate. A row with neither fork omitted
pins just the largest even initial segment of the remaining coordinates.
-/
namespace Seaweed.Classical
open RootBits Cascade

def bcRow (r : ℕ) (bits : List Bool) : Row (Fin r) :=
  incidence r (blocks bits) (r - (blocks bits).sum) false

def dCuts (bits : List Bool) : List Bool :=
  match bits.reverse with
  | b :: a :: v => (v.reverse ++ [a && b, a || b])
  | _ => bits

def dSign (bits : List Bool) : Bool :=
  match bits.reverse with
  | b :: a :: _ => a && !b
  | _ => false

@[simp] theorem dCuts_last (u : List Bool) (a b : Bool) :
    dCuts (u ++ [a,b]) = u ++ [a && b,a || b] := by simp [dCuts]

@[simp] theorem dSign_last (u : List Bool) (a b : Bool) :
    dSign (u ++ [a,b]) = (a && !b) := by simp [dSign]

def dRow (r : ℕ) (bits : List Bool) : Row (Fin r) :=
  let xs := blocks (dCuts bits)
  let t := r - xs.sum
  incidence r xs (t - t % 2) (dSign bits)

def bc (r : ℕ) (a : Composition (r+1)) := bcRow r (List.ofFn a)
def d (r : ℕ) (a : Composition (r+1)) := dRow r (List.ofFn a)

theorem blocks_last (u : List Bool) : (blocks (u ++ [true])).sum = u.length+1 := by
  change (TypeC.parts true 0 ((u ++ [true]).map _)).sum = _
  rw [Cert.sum_ends (by simp [Ends])]
  simp

theorem blocks_blank (u : List Bool) : blocks (u ++ [false]) = blocks u := by
  simp only [blocks, bitWord, List.map_append,List.map_cons,List.map_nil,Cert.parts_append]
  simp [TypeC.parts]

theorem blocks_short (u : List Bool) : blocks (u ++ [false,false]) = blocks u := by
  rw [show u ++ [false,false] = (u ++ [false]) ++ [false] by simp,blocks_blank,blocks_blank]

theorem blocks_full (u : List Bool) (a : Bool) :
    (blocks (u ++ [a,true])).sum = u.length+2 := by
  rw [show u ++ [a,true] = (u ++ [a]) ++ [true] by simp,blocks_last]
  simp

theorem ends_pair {α : Type} {u : List α} (h : 2 ≤ u.length) :
    ∃ v a b, u = v ++ [a,b] := by
  cases hr : u.reverse with
  | nil => simp at hr; simp [hr] at h
  | cons b w =>
    cases w with
    | nil =>
      have hh := congrArg List.length hr
      simp at hh
      omega
    | cons a v =>
      exact ⟨v.reverse,a,b,by simpa using congrArg List.reverse hr⟩

theorem d_shape {u : List Bool} (h : 2 ≤ u.length) :
    (blocks (dCuts u)).sum = u.length ∨
    ((blocks (dCuts u)).sum + 2 ≤ u.length ∧ dSign u = false) := by
  obtain ⟨v,a,b,rfl⟩ := ends_pair h
  have := blocks_le v
  cases a <;> cases b <;> simp [blocks_full,blocks_short,this]
end Seaweed.Classical
