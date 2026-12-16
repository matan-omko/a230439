import IndexOne.SimpleRoots
import IndexOne.StandardSimpleBase
import IndexOne.SimpleCascadeBase

/-!
# Literal type D cascades on nonadjacent subsets

The two fork roots are not adjacent to each other. When both occur, the
last two coordinates form a paired D tail. When one occurs, the final
two-vertex arc has the corresponding sign. All preceding selected roots
occur as ordinary two-vertex arcs.
-/
noncomputable section
namespace Seaweed.Standard
open Seaweed.Classical RootBits Cascade

namespace Fork

private def chain (u : List Bool) (m p : Bool) :=
  if m || p then u ++ [m && p, true] else u

private theorem chain_prefix {u : List Bool} {m p : Bool} {n : ℕ} (h : n < u.length) :
    (chain u m p)[n]? = u[n]? := by
  unfold chain
  split
  · exact List.getElem?_append_left h
  · rfl

private theorem chain_false {u : List Bool} {m p : Bool} {n : ℕ} :
    (chain u m p)[n]? = some false ↔
      (n < u.length ∧ u[n]? = some false) ∨ (n = u.length ∧ m ≠ p) := by
  by_cases h : n < u.length
  · rw [chain_prefix h]
    simp [h, h.ne]
  by_cases he : n = u.length
  · subst n
    cases m <;> cases p <;> simp [chain, List.getElem?_append_right]
  have hn : u.length < n := by omega
  cases m <;> cases p <;> simp [chain, h, he, List.getElem?_append_right hn.le,
    List.getElem?_eq_none hn.le] <;>
    rcases hd : n - u.length with _|_|k <;> simp_all <;> omega

private structure Data {r : ℕ} (a : Composition (r+1)) (u : List Bool) (m p : Bool) : Prop where
  bits : List.ofFn a = u ++ [m,p]
  length : u.length + 2 = r
  nonadjacent : ∀ i j : Fin r, a i = false → a j = false → ¬ adjacent .D r i j

variable {r : ℕ} {a : Composition (r+1)} {u : List Bool} {m p : Bool} (d : Data a u m p)

private def minus (d : Data a u m p) : Fin r := ⟨u.length, by have := d.length; omega⟩
private def plus (d : Data a u m p) : Fin r := ⟨u.length + 1, by have := d.length; omega⟩

include d in
private theorem bit (i : Fin r) : (u ++ [m,p])[i.val]? = some (a i) := by
  rw [← d.bits, List.getElem?_ofFn, dif_pos (show i.val < r+1-1 from i.isLt)]
  rfl

private theorem bit_minus : a (minus d) = m := by
  have h := bit d (minus d)
  simpa [minus, List.getElem?_append_right] using h.symm

private theorem bit_plus : a (plus d) = p := by
  have h := bit d (plus d)
  simpa [plus, List.getElem?_append_right] using h.symm

include d in
private theorem followed (n : ℕ) (hn : (chain u m p)[n]? = some false) :
    (chain u m p)[n+1]? = some true := by
  have hl := d.length
  rcases chain_false.mp hn with ⟨h, hu⟩|⟨rfl, hmp⟩
  · let i : Fin r := ⟨n, by omega⟩
    have hi : a i = false := Option.some.inj
      ((bit d i).symm.trans ((List.getElem?_append_left h).trans hu))
    by_cases h' : n+1 < u.length
    · let j : Fin r := ⟨n+1, by omega⟩
      have hj : a j = true := by
        by_contra! hj
        exact d.nonadjacent i j hi (by simpa using hj)
          (by simp [adjacent, i, j]; omega)
      rw [chain_prefix h', ← List.getElem?_append_left (l₂ := [m,p]) h']
      exact (bit d j).trans (congrArg some hj)
    · have he : n+1 = u.length := by omega
      have hm : m = true := by
        cases hm : m
        · exact (d.nonadjacent i (minus d) hi ((bit_minus d).trans hm)
            (by simp [adjacent, i, minus]; omega)).elim
        · rfl
      have hp : p = true := by
        cases hp : p
        · exact (d.nonadjacent i (plus d) hi ((bit_plus d).trans hp)
            (by simp [adjacent, i, plus]; omega)).elim
        · rfl
      simp [chain, hm, hp, he, List.getElem?_append_right]
  · cases m <;> cases p <;> simp_all [chain, List.getElem?_append_right]

include d in
private theorem isolated : Isolated (chain u m p) := by
  intro n hn
  rw [followed d n hn]
  simp

include d in
private theorem chain_sum : (blocks (chain u m p)).sum = (chain u m p).length := by
  have he : (chain u m p).getLast? ≠ some false := by
    intro h
    obtain ⟨v, hv⟩ := List.getLast?_eq_some_iff.mp h
    have hc := followed d v.length (by simp [hv, List.getElem?_append_right])
    simp [hv, List.getElem?_append_right] at hc
  rw [isolated_sum (isolated d), if_neg he, Nat.sub_zero]

variable (K : Type) [Field K]

private theorem chain_selected (i : Fin r) :
    (chain u m p)[i.val]? = some false ↔
      (i.val < u.length ∧ a i = false) ∨ (i = minus d ∧ m ≠ p) := by
  rw [chain_false, Fin.ext_iff]
  have h (hi : i.val < u.length) : u[i.val]? = some (a i) :=
    (List.getElem?_append_left hi).symm.trans (bit d i)
  by_cases hi : i.val < u.length
  · rw [h hi, Option.some.injEq]
    rfl
  · simp [hi, minus]

private theorem edge_root (s : Bool) (i j : Fin r) (h : i.val+1 = j.val) :
    Atom.form K (edge s i j) = if s = true ∧ j.val+1 = r then simpleRoot K .D r j
      else simpleRoot K .D r i := by
  have hi : i.val + 1 ≠ r := by omega
  unfold edge
  split
  · rename_i hh
    have he : r-2 = i.val := by omega
    simp [simpleRoot, hh.2, he, coord, i.isLt, j.isLt, Atom.form]
  · simp [simpleRoot, hi, h, coord, i.isLt, j.isLt, Atom.form, j.isLt.ne]

private theorem fork_tail (f : RootSpace K r) :
    f ∈ paired K r (chain u m p).length
        ((r - (chain u m p).length) - (r - (chain u m p).length) % 2) ↔
      m = false ∧ p = false ∧
        (simpleRoot K .D r (minus d) = f ∨ simpleRoot K .D r (plus d) = f) := by
  have hl := d.length
  cases m <;> cases p
  · have he : r - u.length = 2 := by omega
    have h₁ : u.length+1 ≠ r := by omega
    have h₂ : r - 2 = u.length := by omega
    simp [chain, he, paired, simpleRoot, minus, plus, h₁, hl, h₂, eq_comm, or_comm]
  all_goals simp [chain, show r - (u.length + 2) = 0 by omega, paired]

private theorem fork_blocks (u : List Bool) (m p : Bool) :
    blocks (u ++ [m && p, m || p]) = blocks (chain u m p) := by
  cases m <;> cases p <;> simp [chain, blocks_short]

private theorem fork_arcs (f : RootSpace K r) :
    f ∈ Atom.form K '' incidence r (blocks (chain u m p)) 0 (m && !p) ↔
      (∃ i : Fin r, i.val < u.length ∧ a i = false ∧ simpleRoot K .D r i = f) ∨
      (m = false ∧ p = true ∧ simpleRoot K .D r (minus d) = f) ∨
      (m = true ∧ p = false ∧ simpleRoot K .D r (plus d) = f) := by
  have hl := d.length
  constructor
  · rintro ⟨e, he, hf⟩
    obtain ⟨i, j, hj, hi, _, rfl⟩ := (isolated_incidence (isolated d) _ e).mp he
    rw [edge_root K _ i j hj] at hf
    rcases (chain_selected d i).mp hi with ⟨hl', ha⟩|⟨rfl, hmp⟩
    · rw [if_neg (by omega)] at hf
      exact .inl ⟨i, hl', ha, hf⟩
    · have he : j = plus d := Fin.ext hj.symm
      subst j
      have hj' : (plus d).val+1 = r := hl
      right
      cases m <;> cases p <;> simp_all
  · have add (i j : Fin r) (h : i.val+1 = j.val) (hi : (chain u m p)[i.val]? = some false)
        (hf : (if (m && !p) = true ∧ j.val+1 = r then simpleRoot K .D r j
          else simpleRoot K .D r i) = f) :
        f ∈ Atom.form K '' incidence r (blocks (chain u m p)) 0 (m && !p) := by
      exact ⟨_, (isolated_incidence (isolated d) _ _).mpr
        ⟨i,j,h,hi,by rw [← h]; exact followed d _ hi,rfl⟩, (edge_root K _ i j h).trans hf⟩
    rintro (⟨i, hi, ha, hf⟩|⟨hm, hp, hf⟩|⟨hm, hp, hf⟩)
    · refine add i ⟨i.val+1, by omega⟩ rfl ((chain_selected d i).mpr (.inl ⟨hi, ha⟩)) ?_
      rw [if_neg (by dsimp; omega)]
      exact hf
    · refine add (minus d) (plus d) rfl
        ((chain_selected d _).mpr (.inr ⟨rfl, by simp [hm, hp]⟩)) ?_
      simpa [hm] using hf
    · refine add (minus d) (plus d) rfl
        ((chain_selected d _).mpr (.inr ⟨rfl, by simp [hm, hp]⟩)) ?_
      have h : (plus d).val + 1 = r := hl
      rw [if_pos ⟨by simp [hm, hp], h⟩]
      exact hf

private theorem selection (f : RootSpace K r) :
    f ∈ simpleRoot K .D r '' {i | a i = false} ↔
      (∃ i : Fin r, i.val < u.length ∧ a i = false ∧ simpleRoot K .D r i = f) ∨
      (m = false ∧ simpleRoot K .D r (minus d) = f) ∨
      (p = false ∧ simpleRoot K .D r (plus d) = f) := by
  have hl := d.length
  constructor
  · rintro ⟨i, hi, hf⟩
    change a i = false at hi
    by_cases he : i.val < u.length
    · exact .inl ⟨i, he, hi, hf⟩
    by_cases hm : i.val = u.length
    · have h : i = minus d := Fin.ext hm
      subst i
      exact .inr (.inl ⟨(bit_minus d).symm.trans hi, hf⟩)
    · have h : i = plus d := Fin.ext (by dsimp [plus]; omega)
      subst i
      exact .inr (.inr ⟨(bit_plus d).symm.trans hi, hf⟩)
  · rintro (⟨i, _, hi, hf⟩|⟨hm, hf⟩|⟨hp, hf⟩)
    · exact ⟨i, hi, hf⟩
    · exact ⟨minus d, (bit_minus d).trans hm, hf⟩
    · exact ⟨plus d, (bit_plus d).trans hp, hf⟩

include d in
private theorem literal_eq :
    CascadeLimit.literal K .D r a = simpleRoot K .D r '' {i | a i = false} := by
  change rootsD K r a = _
  unfold rootsD roots
  dsimp only
  rw [d.bits, dCuts_last, dSign_last, fork_blocks, chain_sum d]
  ext f
  rw [Set.mem_union, fork_arcs d K, fork_tail d K, selection d K]
  cases m <;> cases p <;> simp

end Fork

theorem simple_cascade_D (K : Type) [Field K] {r : ℕ} (hr : 2 ≤ r)
    (a : Composition (r+1))
    (ha : ∀ i j : Fin r, a i = false → a j = false → ¬ adjacent .D r i j) :
    CascadeLimit.literal K .D r a = simpleRoot K .D r '' {i | a i = false} := by
  have h : (List.ofFn a).length = r := by simp
  obtain ⟨u, m, p, he⟩ := ends_pair (show 2 ≤ (List.ofFn a).length by omega)
  rw [he] at h
  exact Fork.literal_eq (u := u) (m := m) (p := p) ⟨he, by simpa using h, ha⟩ K

end Seaweed.Standard
