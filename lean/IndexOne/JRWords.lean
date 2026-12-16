import IndexOne.Parts
import IndexOne.JRPal
/-! Counting vertices by partial rows agrees with the block-reversal graph.
At the shared endpoint a singleton supplies a fixed point, so connectivity
alone is sufficient to certify a type A path. -/
namespace Seaweed.JR
open TypeC Cert

theorem flat_cat (a b : List ℕ) (f : ℕ → Bool) :
    Flat (a ++ b) f ↔ Flat a f ∧ Flat b (fun i => f (a.sum + i)) := by
  induction a generalizing f with
  | nil => simp [Flat]
  | cons k a ih =>
    simp only [List.cons_append, Flat, ih, List.sum_cons, Nat.add_assoc, and_assoc]

def complete (b : Bool) (w : Word) := parts b 0 (w ++ [some b])

theorem complete_sum (b : Bool) (w : Word) : (complete b w).sum = w.length + 1 := by
  unfold complete
  rw [sum_ends (by simp [Ends])]
  simp

theorem flat_full (b : Bool) (w : Word) (f : ℕ → Bool) :
    Flat (complete b w) f ↔ ∀ i ≤ w.length, f (revAt b w i) = f i := by
  by_cases h : some b ∈ w
  · obtain ⟨u,v,rfl⟩ := List.append_of_mem h
    have he : complete b (u ++ some b :: v) = complete b u ++ complete b v := by
      change parts b 0 ((u ++ some b :: v) ++ [some b]) = _
      rw [List.append_assoc, List.cons_append, parts_ended]
      unfold complete
      rw [parts_ended b 0 u []]
      simp [parts]
    rw [he, flat_cat, complete_sum, flat_full b u f, flat_full b v]
    simp only [List.length_append, List.length_cons]
    constructor
    · rintro ⟨left,right⟩ i hi
      by_cases hl : i ≤ u.length
      · rw [revAt_cut_left u v b hl]
        exact left i hl
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show u.length + 1 ≤ i by omega)
      rw [revAt_cut_right]
      exact right j (by omega)
    · intro hh
      constructor
      · intro i hi
        rw [← revAt_cut_left u v b hi]
        exact hh i (by omega)
      · intro j hj
        rw [← revAt_cut_right u v b j]
        exact hh _ (by omega)
  · have he : complete b w = [w.length+1] := by
      unfold complete
      rw [parts_ended, (parts_none b 0 w).mpr h]
      simp [parts]
    rw [he,Flat,Flat,and_true]
    unfold Pal
    simp only [Nat.lt_succ_iff, Nat.add_sub_cancel]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [revAt_full h hi]
termination_by w.length
decreasing_by all_goals subst_vars; simp <;> omega

theorem flat_ending {u : Word} {b : Bool} (h : Ends b u) (f : ℕ → Bool) :
    Flat (parts b 0 u) f ↔ ∀ i ≤ u.length, f (revAt b u i) = f i := by
  rw [← flat_full]
  unfold complete
  rw [parts_ended, sum_ends h, flat_cat]
  have one (g : ℕ → Bool) : Pal 1 g := by
    intro i hi
    have : i = 0 := by omega
    simp [this]
  simp [parts,Flat,one]

theorem path_of_endpoint {u : Word} {b : Bool} (h : Ends b u) (hc : Connected u) :
    Path u := by
  let z : Fin (u.length + 1) := ⟨u.length, Nat.lt_succ_self _⟩
  have hz : flipAt u b z = z := by
    apply Fin.ext
    change revAt b u u.length = u.length
    obtain ⟨a,rfl⟩ := List.getLast?_eq_some_iff.mp h
    rw [List.length_append, show [some b].length = 1 from rfl]
    simpa [revAt,run] using revAt_cut_right a [] b 0
  rw [← transitive_iff_path,word_orbit]
  apply Orbit.from_endpoint (flip_involutive u true) (flip_involutive u false)
    z _ ((word_connected u).mp hc)
  cases b
  · exact Or.inr hz
  · exact Or.inl hz

theorem conn_path {u : Word} (b : Bool) (h : Ends b u) :
    Conn (parts b 0 u) (parts (!b) 0 (u ++ [some (!b)])) ↔ Path u := by
  change Conn (parts b 0 u) (complete (!b) u) ↔ Path u
  unfold Conn
  rw [sum_ends h, complete_sum, max_eq_right (by omega)]
  simp only [flat_ending h, flat_full, Nat.lt_succ_iff]
  constructor
  · intro hc
    apply path_of_endpoint h
    exact fun f hf => hc f (hf b) (hf (!b))
  · rintro ⟨hc,_⟩ f h₁ h₂
    apply hc f
    intro r
    by_cases hr : r = b
    · exact hr.symm ▸ h₁
    have he : r = !b := by cases r <;> cases b <;> simp_all
    rw [he]
    exact h₂

end Seaweed.JR
