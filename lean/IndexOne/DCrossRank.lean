import IndexOne.DCrossMirror
import IndexOne.DCrossOrbit
import IndexOne.ClassicalRows
import IndexOne.CascadeRank

/-!
# The full-row crossing criterion from signed incidence ranks

Both rows full implies there are no pins. The dimensional condition
forces even block lengths. Eliminating one parity class leaves a
signed permutation on the halved vertices. It has trivial kernel
precisely for one orbit with opposite fork choices.
-/
namespace Seaweed.Classical
open RootBits (blocks blocks_le)
open CutPair (Columns columns Trans)
open Cascade (span incidence incidence_rk compl_iff)
open TypeD (Aligned Cross halve)

private theorem full_compl {r : ℕ} (u : Columns) (h : r = u.length+2)
    (a b s t : Bool) :
    IsCompl (span ℚ (incidence r (blocks (u.map Prod.fst ++ [a,true])) 0 s))
      (span ℚ (incidence r (blocks (u.map Prod.snd ++ [b,true])) 0 t)) ↔
    a = false ∧ b = false ∧ Aligned u ∧ s ≠ t ∧ Trans (halve u) := by
  subst r
  rw [compl_iff, incidence_rk ℚ s (by simp [blocks_full]),
    incidence_rk ℚ t (by simp [blocks_full])]
  simp only [Nat.add_zero]
  rw [TypeD.full_size_iff, and_comm]
  have e (hu : Aligned u) :
      (∀ w : Fin (u.length+2) → ℚ,
        Cascade.Valid (incidence _ (blocks (u.map Prod.fst ++ [false,true])) 0 s) w →
        Cascade.Valid (incidence _ (blocks (u.map Prod.snd ++ [false,true])) 0 t) w →
        w = 0) ↔ s ≠ t ∧ Trans (halve u) := by
    have hf (f : Bool × Bool → Bool) (hf : f (false,false) = false) :
        u.map f = TypeD.doubleBits ((halve u).map f) := by
      rw [← TypeD.double_map f hf, TypeD.double_halve hu]
    rw [hf Prod.fst rfl,hf Prod.snd rfl,
      TypeD.trivial_iff_law (halve u) (by have := TypeD.length_halve hu; omega),
      TypeD.sign_orbit]
  constructor
  · rintro ⟨⟨rfl,rfl,hu⟩,h⟩
    exact ⟨rfl,rfl,hu,(e hu).mp h⟩
  · rintro ⟨rfl,rfl,hu,h⟩
    exact ⟨⟨rfl,rfl,hu⟩,(e hu).mpr h⟩

private theorem fork_choices (a b c d : Bool) (ha : (a || b) = true) (hb : (c || d) = true) :
    ((a && b) = false ∧ (c && d) = false ∧ (a && !b) ≠ (c && !d)) ↔
    ∃ e : Bool, [(a,c),(b,d)] = [(e,!e),(!e,e)] := by
  revert ha hb
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem raw_fork {r : ℕ} (p : TypeB.Pair r) (u : Columns) (a b c d : Bool)
    (h : (columns r p).val = u ++ [(a,c),(b,d)]) :
    Cross r p ↔ (∃ e : Bool, [(a,c),(b,d)] = [(e,!e),(!e,e)]) ∧
      Aligned u ∧ Trans (halve u) := by
  constructor
  · rintro ⟨v,e,hv,h₁,h₂⟩
    obtain ⟨rfl,hh⟩ := List.append_inj' (h.symm.trans hv) rfl
    exact ⟨⟨e,hh⟩,h₁,h₂⟩
  · rintro ⟨⟨e,he⟩,h₁,h₂⟩
    exact ⟨u,e,by rw [h,he],h₁,h₂⟩

private theorem is_full {r : ℕ} {u : List Bool} {a b : Bool}
    (h : (blocks (dCuts (u ++ [a,b]))).sum = r) (hr : r = u.length+2) :
    (a || b) = true := by
  rw [dCuts_last] at h
  cases a <;> cases b <;> try rfl
  change (blocks (u ++ [false,false])).sum = r at h
  rw [blocks_short] at h
  have := blocks_le u
  omega

private theorem fullRow {r : ℕ} {u : List Bool} {a b : Bool}
    (h : (blocks (dCuts (u ++ [a,b]))).sum = r) (ha : (a || b) = true) :
    dRow r (u ++ [a,b]) =
      incidence r (blocks (u ++ [a && b,true])) 0 (a && !b) := by
  unfold dRow
  simp only [h,Nat.sub_self,Nat.zero_mod]
  rw [dCuts_last,dSign_last,ha]

theorem cross_iff {r : ℕ} (p : TypeB.Pair r)
    (h₁ : (blocks (dCuts (List.ofFn p.1))).sum = r)
    (h₂ : (blocks (dCuts (List.ofFn p.2))).sum = r) (hr : 2 ≤ r) :
    IsCompl (span ℚ (dRow r (List.ofFn p.1))) (span ℚ (dRow r (List.ofFn p.2))) ↔
      TypeD.Cross r p := by
  have hn := (columns r p).property
  obtain ⟨u,⟨a,c⟩,⟨b,d⟩,hu⟩ := ends_pair (show 2 ≤ (columns r p).val.length by omega)
  rw [hu] at hn
  simp only [List.length_append, List.length_cons,List.length_nil] at hn
  obtain ⟨hx,hy⟩ := RootBits.rows r p
  simp only [hu,List.map_append,List.map_cons,List.map_nil] at hx hy
  rw [← hx] at h₁
  rw [← hy] at h₂
  have ha := is_full h₁ (by rw [List.length_map, hn])
  have hb := is_full h₂ (by rw [List.length_map, hn])
  rw [← hx,← hy,fullRow h₁ ha,fullRow h₂ hb,full_compl u hn.symm,raw_fork p u a b c d hu,
    ← fork_choices a b c d ha hb]
  tauto

end Seaweed.Classical
