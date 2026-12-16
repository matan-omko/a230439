import IndexOne.IncidenceRoots

/-!
# Reversal rows for isolated selected roots

No pair of consecutive selected bits occurs. Completed blocks then have
length one or two, and the two-vertex arcs occur exactly at false-true
pairs. The final singleton, when present, is unfinished.
-/

namespace Seaweed.Standard
open Seaweed.Classical Cascade RootBits

def Isolated (w : List Bool) : Prop :=
  ∀ i : ℕ, w[i]? = some false → w[i+1]? ≠ some false

theorem Isolated.tail {w : List Bool} {b : Bool} (hw : Isolated (b :: w)) : Isolated w := by
  intro i hi
  simpa only [List.getElem?_cons_succ] using hw (i+1) hi

private theorem one (w : List Bool) : blocks (true :: w) = 1 :: blocks w := rfl
private theorem two (w : List Bool) : blocks (false :: true :: w) = 2 :: blocks w := rfl

theorem isolated_sum {w : List Bool} (hw : Isolated w) :
    (blocks w).sum = w.length - (if w.getLast? = some false then 1 else 0) := by
  match w with
  | [] => rfl
  | [false] => rfl
  | false :: false :: _ => exact (hw 0 rfl rfl).elim
  | true :: u =>
    rw [one, List.sum_cons, isolated_sum hw.tail]
    cases u with
    | nil => rfl
    | cons c u => simp only [List.getLast?_cons_cons,List.length_cons]; split <;> omega
  | false :: true :: u =>
    rw [two, List.sum_cons, isolated_sum hw.tail.tail]
    cases u with
    | nil => rfl
    | cons c u => simp only [List.getLast?_cons_cons,List.length_cons]; split <;> omega

private theorem row_nil (r d : ℕ) (s : Bool) : rowAt r d [] 0 s = ∅ := by
  ext a
  rw [rowAt]
  exact ⟨by rintro ⟨i,h,h',_⟩; omega,fun h => h.elim⟩

private theorem isolated_at {r : ℕ} {w : List Bool} (hw : Isolated w)
    (s : Bool) (a : Atom (Fin r)) (d : ℕ) :
    a ∈ rowAt r d (blocks w) 0 s ↔
      ∃ (i j : Fin r) (k : ℕ), i.val = d + k ∧ i.val+1 = j.val ∧
        w[k]? = some false ∧ w[k+1]? = some true ∧ a = edge s i j := by
  match w with
  | [] =>
    change a ∈ rowAt r d [] 0 s ↔ _
    simp [row_nil]
  | [false] =>
    change a ∈ rowAt r d [] 0 s ↔ _
    simp [row_nil]
  | false :: false :: _ => exact (hw 0 rfl rfl).elim
  | true :: u =>
    rw [one,rowAt,Set.mem_union,isolated_at hw.tail]
    constructor
    · rintro (⟨i,j,h1,h2,_⟩|⟨i,j,k,hk,hj,hi,hl,he⟩)
      · omega
      · exact ⟨i,j,k+1,by omega,hj,hi,hl,he⟩
    · rintro ⟨i,j,_|k,hk,hj,hi,hl,he⟩
      · cases hi
      · exact .inr ⟨i,j,k,by omega,hj,hi,hl,he⟩
  | false :: true :: u =>
    rw [two,rowAt,Set.mem_union,isolated_at hw.tail.tail]
    constructor
    · rintro (⟨i,j,h1,h2,h3,he⟩|⟨i,j,k,hk,hj,hi,hl,he⟩)
      · exact ⟨i,j,0,by omega,by omega,rfl,rfl,he⟩
      · exact ⟨i,j,k+2,by omega,hj,hi,hl,he⟩
    · rintro ⟨i,j,_|_|k,hk,hj,hi,hl,he⟩
      · exact .inl ⟨i,j,by omega,by omega,by omega,he⟩
      · cases hi
      · exact .inr ⟨i,j,k,by omega,hj,hi,hl,he⟩

theorem isolated_incidence {r : ℕ} {w : List Bool} (hw : Isolated w) (s : Bool)
    (a : Atom (Fin r)) :
    a ∈ incidence r (blocks w) 0 s ↔
      ∃ i j : Fin r, i.val+1 = j.val ∧ w[i.val]? = some false ∧
        w[j.val]? = some true ∧ a = edge s i j := by
  rw [incidence,isolated_at hw]
  constructor
  · rintro ⟨i,j,k,hk,hj,hi,hl,he⟩
    have hk' : k = i.val := by omega
    subst k
    exact ⟨i,j,hj,hi,by rwa [← hj],he⟩
  · rintro ⟨i,j,hj,hi,hl,he⟩
    exact ⟨i,j,i.val,by omega,hj,hi,by rwa [hj],he⟩

end Seaweed.Standard
