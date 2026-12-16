import IndexOne.LineRev

/-!
# The middle roots of a type A block

Each arc is ordered from left to right. To identify its endpoints, test
the incidence equations on the indicator of a single reversal orbit.
Conversely, a missing arc for a two-element orbit would make the indicator
of just its first vertex a solution, contradicting reversal invariance.
-/

namespace Seaweed.Standard.Line
open Cascade

variable {r : ℕ}

private theorem ordered (d : ℕ) (xs : List ℕ) {e : Atom (V r)}
    (he : e ∈ rowAt (r+1) d xs 0 false) :
    ∃ i j : V r, i < j ∧ e = Atom.same i j := by
  induction xs generalizing d with
  | nil =>
    rw [rowAt] at he
    obtain ⟨i,h,h',_⟩ := he
    omega
  | cons n xs ih =>
    rw [rowAt,Set.mem_union] at he
    rcases he with ⟨i,j,hl,hu,hs,rfl⟩ | he
    · exact ⟨i,j,by change i.val < j.val; omega,rfl⟩
    · exact ih _ he

private theorem same_rev (a : Row r) (i j : V r) (hi : i < j)
    (he : Atom.same i j ∈ CascadeA.row a) : rev a i = j := by
  let f : V r → ℤ := fun k => if k = i ∨ k = rev a i then 1 else 0
  have hrev : Function.Involutive (rev a) := MaskBridge.row_involutive (n := r+1) a
  have hf : Valid (CascadeA.row a) f := by
    apply (CascadeA.valid_row a f).mpr
    intro k
    change f (rev a k) = f k
    have h : rev a k = i ↔ k = rev a i := by
      constructor
      · intro e
        rw [← e,hrev k]
      · intro e
        rw [e,hrev i]
    simp only [f,h,hrev.injective.eq_iff,or_comm]
  have h : f i = f j := hf _ he
  by_contra hn
  simp [f,hi.ne',Ne.symm hn] at h

theorem mid_raw (a : Row r) (i j : V r) :
    Atom.same i j ∈ CascadeA.row a ↔ i < j ∧ rev a i = j := by
  constructor
  · intro he
    obtain ⟨u,v,huv,heq⟩ := ordered (r := r) _ _ he
    obtain ⟨rfl,rfl⟩ := Atom.same.inj heq
    exact ⟨huv,same_rev a i j huv he⟩
  · rintro ⟨hij,hrev⟩
    by_contra hn
    let f : V r → ℤ := fun k => if k = i then 1 else 0
    have hf : Valid (CascadeA.row a) f := by
      intro e he
      obtain ⟨u,v,huv,rfl⟩ := ordered (r := r) _ _ he
      have hu := same_rev a u v huv he
      have h1 : u ≠ i := by
        rintro rfl
        exact hn (hrev ▸ (hu.symm ▸ he : Atom.same u (rev a u) ∈ CascadeA.row a))
      have h2 : v ≠ i := by
        rintro rfl
        have e : u = j := by
          rw [← hrev,← hu]
          exact (MaskBridge.row_involutive (n := r+1) a u).symm
        exact (huv.trans hij).ne e
      change f u = f v
      simp [f,h1,h2]
    have h : f (rev a i) = f i := (CascadeA.valid_row a f).mp hf i
    simp [hrev,f,hij.ne'] at h

/-- A cascade root is precisely the root of a mirrored pair in a single block. -/
theorem mid_iff (a : Row r) (i j : V r) :
    Atom.same i j ∈ CascadeA.row a ↔ i < j ∧ Link a i j ∧ rev a i = j := by
  rw [mid_raw]
  exact ⟨fun ⟨hlt,h⟩ => ⟨hlt,h ▸ (rev_link a i).1,h⟩,fun h => ⟨h.1,h.2.2⟩⟩

end Seaweed.Standard.Line
