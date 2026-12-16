import IndexOne.SimpleCascadeBase
import IndexOne.SimpleRoots
import IndexOne.StandardSimpleBase

/-!
# Isolated simple roots in classical cascades A, B and C

Every completed block of size two contributes its only edge. In B and C
an unfinished block, if present, is a single coordinate and contributes
the literal short or long final simple root.
-/

namespace Seaweed.Standard
open Seaweed.Classical Cascade RootBits

variable {r : ℕ} {X : Family}

theorem isolated_abc (a : Composition (r+1)) (hX : X ≠ .D)
    (ha : ∀ i j : Fin r, a i = false → a j = false → ¬ adjacent X r i j) :
    Isolated (List.ofFn a) := by
  intro i hi hj
  rw [List.getElem?_ofFn] at hi hj
  split at hi <;> simp only [reduceCtorEq, Option.some.injEq] at hi
  · split at hj <;> simp only [reduceCtorEq, Option.some.injEq] at hj
    · exact ha _ _ hi hj (by simp [adjacent,hX])

private theorem false_append {w : List Bool} {i : ℕ} :
    (w ++ [true])[i]? = some false ↔ w[i]? = some false := by
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := w) (by omega)]
    cases i - w.length <;> simp

private theorem isolated_next {w : List Bool} (hw : Isolated w) {i : ℕ}
    (hi : w[i]? = some false) (hj : i+1 < w.length) : w[i+1]? = some true := by
  have hn := hw i hi
  rw [List.getElem?_eq_getElem hj] at hn ⊢
  cases h : w[i+1] <;> simp_all

private theorem isolated_close {w : List Bool} (hw : Isolated w) : Isolated (w ++ [true]) :=
  fun i hi hj => hw i (false_append.mp hi) (false_append.mp hj)

private theorem at_fin (a : Composition (r+1)) (i : Fin r) :
    (List.ofFn a)[i.val]? = some (a i) := by
  rw [List.getElem?_ofFn,dif_pos (show i.val < r+1-1 from i.isLt)]
  rfl

variable (K : Type) [Field K]

private theorem simpleA (a : Composition (r+1)) (hw : Isolated (List.ofFn a)) :
    rootsA K r a = simpleRoot K .A r '' {i | a i = false} := by
  ext f
  constructor
  · rintro ⟨i,j,hij,rfl⟩
    obtain ⟨p,q,hpq,hp,_,he⟩ :=
      (isolated_incidence (r := r+1) (isolated_close hw) false (.same i j)).mp hij
    change Atom.same i j = Atom.same p q at he
    obtain ⟨rfl,rfl⟩ := Atom.same.inj he
    let u : Fin r := ⟨i.val,by omega⟩
    have hi := false_append.mp hp
    change (List.ofFn a)[u.val]? = some false at hi
    rw [at_fin] at hi
    exact ⟨u,Option.some.inj hi, by simp [simpleRoot,u,hpq]⟩
  · rintro ⟨i, hi, rfl⟩
    let p : Fin (r+1) := ⟨i.val,by omega⟩
    let q : Fin (r+1) := ⟨i.val+1,by omega⟩
    have hp : (List.ofFn a ++ [true])[p.val]? = some false :=
      false_append.mpr ((at_fin a i).trans (congrArg some hi))
    refine ⟨p,q,(isolated_incidence (isolated_close hw) false _).mpr ?_,by simp [simpleRoot,p,q]⟩
    exact ⟨p,q,rfl,hp,isolated_next (isolated_close hw) hp (by simp [p]),rfl⟩

private theorem edge_form (i j : Fin r) :
    Atom.form K (edge false i j) = coord K r i.val - coord K r j.val := by
  simp [edge,coord,i.isLt,j.isLt,Atom.form]

private theorem simpleBC (a : Composition (r+1)) (hX : X ≠ .D)
    (hw : Isolated (List.ofFn a)) (last : Fin r) (hl : last.val+1 = r)
    (T : Set (RootSpace K r))
    (hT : T = if a last = false then {simpleRoot K X r last} else ∅) :
    roots K r (blocks (List.ofFn a)) false T = simpleRoot K X r '' {i | a i = false} := by
  rw [roots,hT]
  ext f
  constructor
  · rintro (⟨e,he,rfl⟩|hf)
    · obtain ⟨i,j,hij,hi,_,rfl⟩ := (isolated_incidence hw false e).mp he
      rw [at_fin] at hi
      have hi' : i.val+1 ≠ r := by omega
      exact ⟨i,Option.some.inj hi, by rw [edge_form]; simp [simpleRoot,hX,hi',hij,j.isLt.ne]⟩
    · split at hf
      · rename_i ha
        exact ⟨last,ha, (Set.mem_singleton_iff.mp hf).symm⟩
      · contradiction
  · rintro ⟨i,hi,rfl⟩
    change a i = false at hi
    by_cases h : i.val+1 = r
    · have h' : i = last := Fin.ext (by omega)
      subst i
      exact .inr (by simp [hi])
    · let j : Fin r := ⟨i.val+1,by omega⟩
      have hf : (List.ofFn a)[i.val]? = some false := by rw [at_fin,hi]
      have ht := isolated_next hw hf (by simp; omega)
      exact .inl ⟨edge false i j, (isolated_incidence hw false _).mpr ⟨i,j,rfl,hf,ht,rfl⟩,
        by rw [edge_form]; simp [simpleRoot,h,hX,j]⟩

private theorem sum_bc (a : Composition (r+1)) (hw : Isolated (List.ofFn a))
    (last : Fin r) (hl : last.val+1 = r) :
    (blocks (List.ofFn a)).sum = r - (if a last = false then 1 else 0) := by
  have he : (List.ofFn a).getLast? = some (a last) := by
    rw [List.getLast?_eq_getElem?,show (List.ofFn a).length - 1 = last.val by simp; omega]
    exact at_fin a last
  rw [isolated_sum hw,he]
  simp

private theorem simpleB (a : Composition (r+1)) (hr : 0 < r) (hw : Isolated (List.ofFn a)) :
    rootsB K r a = simpleRoot K .B r '' {i | a i = false} := by
  let last : Fin r := ⟨r-1,by omega⟩
  have hl : last.val+1 = r := by simp [last]; omega
  apply simpleBC K a (by decide) hw last hl
  rw [sum_bc a hw last hl]
  cases a last with
  | true => simp [paired]
  | false =>
    simp only [if_true,show r - (r-1) = 1 by omega,paired]
    have hz : coord K r r = 0 := by simp [coord]
    simp only [simpleRoot,hl,hz,sub_zero]
    simp [last]

private theorem simpleC (a : Composition (r+1)) (hr : 0 < r) (hw : Isolated (List.ofFn a)) :
    rootsC K r a = simpleRoot K .C r '' {i | a i = false} := by
  let last : Fin r := ⟨r-1,by omega⟩
  have hl : last.val+1 = r := by simp [last]; omega
  apply simpleBC K a (by decide) hw last hl
  rw [sum_bc a hw last hl]
  cases a last with
  | true =>
    ext f
    simp [doubled]
    omega
  | false =>
    ext f
    simp only [if_true,show r - (r-1) = 1 by omega,doubled,Set.mem_setOf_eq,
      Set.mem_singleton_iff,simpleRoot,hl,and_self]
    constructor
    · rintro ⟨i,h1,h2,hf⟩
      rwa [show last.val = i by omega]
    · intro hf
      exact ⟨last.val,by omega,by omega,hf⟩

theorem simpleCascadeABC {X : Family} {r : ℕ} (a : Composition (r+1)) (hX : X ≠ .D)
    (hr : X.startsAt ≤ r)
    (ha : ∀ i j : Fin r, a i = false → a j = false → ¬ adjacent X r i j) :
    CascadeLimit.literal K X r a = simpleRoot K X r '' {i | a i = false} := by
  have hw := isolated_abc a hX ha
  cases X with
  | A => exact simpleA K a hw
  | B => exact simpleB K a hr hw
  | C => exact simpleC K a hr hw
  | D => exact (hX rfl).elim

end Seaweed.Standard
