import IndexOne.Words

/-! Odd blocks under reflection, exchange of rows and splitting at a joint. -/
namespace Seaweed

private def endpoint (p : Bool) : Nat := if p then 1 else 0

-- The initial and terminal flags specify the parities of the extra lengths
-- at the two ends. With both flags true this is just oddRow.
private def oddBoth (b p q : Bool) : Word → Nat
  | [] => if p = q then 1 else 0
  | a :: w => if a = some b then endpoint p + oddBoth b true q w
              else oddBoth b (!p) q w

private theorem oddBoth_true (b p : Bool) (w : Word) :
    oddBoth b p true w = oddRow b p w := by
  induction w generalizing p with
  | nil => simp [oddBoth, oddRow]
  | cons a w ih => simp [oddBoth, oddRow, endpoint, ih]

private theorem oddBoth_snoc (b p q : Bool) (a : Letter) (w : Word) :
    oddBoth b p q (w ++ [a]) =
      if a = some b then endpoint q + oddBoth b p true w
      else oddBoth b p (!q) w := by
  induction w generalizing p with
  | nil =>
    by_cases h : a = some b <;> cases p <;> cases q <;> simp [oddBoth, h, endpoint]
  | cons c w ih =>
    simp only [List.cons_append, oddBoth, ih]
    split <;> split <;> omega

private theorem oddBoth_reverse (b p q : Bool) (w : Word) :
    oddBoth b p q w.reverse = oddBoth b q p w := by
  induction w generalizing p q with
  | nil => simp [oddBoth, eq_comm]
  | cons a w ih => simp only [List.reverse_cons, oddBoth_snoc, ih, oddBoth]

theorem oddRow_reverse (b : Bool) (w : Word) :
    oddRow b true w.reverse = oddRow b true w := by
  simpa only [oddBoth_true] using oddBoth_reverse b true true w

theorem total_reverse (w : Word) : Total w.reverse = Total w := by
  simp [Total, oddRow_reverse]

theorem oddRow_swap (b p : Bool) (w : Word) :
    oddRow b p (swap w) = oddRow (!b) p w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    change oddRow b p (Option.map Bool.not a :: swap w) = _
    simp only [oddRow, ih]
    cases a with
    | none => simp
    | some c => cases c <;> cases b <;> simp

theorem total_swap (w : Word) : Total (swap w) = Total w := by
  simp [Total, oddRow_swap, Nat.add_comm]

theorem oddRow_mod (b p : Bool) (w : Word) :
    oddRow b p w % 2 = (w.length + (if p then 1 else 0)) % 2 := by
  induction w generalizing p with
  | nil => cases p <;> simp [oddRow]
  | cons a w ih =>
    have ht := ih true
    have hf := ih false
    cases p <;> simp only [oddRow, List.length_cons, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_false, if_true] at * <;> split <;> omega

theorem total_even (w : Word) : Total w % 2 = 0 := by
  unfold Total
  have h := oddRow_mod true true w
  have k := oddRow_mod false true w
  omega

private theorem oddRow_end (b p : Bool) (u v : Word) (hu : Ends b u) :
    oddRow b p (u ++ v) + 1 = oddRow b p u + oddRow b true v := by
  induction u generalizing p with
  | nil => simp [Ends] at hu
  | cons a u ih =>
    cases u with
    | nil =>
      simp [Ends] at hu
      subst a
      simp [oddRow, Nat.add_assoc, Nat.add_comm]
    | cons c w =>
      have hc : Ends b (c :: w) := by simpa [Ends] using hu
      have ht := ih true hc
      have hf := ih false hc
      rw [List.cons_append, oddRow, oddRow]
      split
      · omega
      · exact ih (!p) hc

private theorem oddRow_start (b : Bool) (u v : Word) (hv : Starts b v) :
    oddRow b true (u ++ v) + 1 = oddRow b true u + oddRow b true v := by
  have h : Ends b v.reverse := by simpa [Ends, Starts] using hv
  have t := oddRow_end b true v.reverse u.reverse h
  rw [← List.reverse_append, oddRow_reverse, oddRow_reverse, oddRow_reverse] at t
  omega

theorem total_append {u v : Word} (h : Joint u v) :
    Total (u ++ v) + 2 = Total u + Total v := by
  obtain ⟨b, hu, hv⟩ := h
  have l := oddRow_end b true u v hu
  have r := oddRow_start (!b) u v hv
  unfold Total
  cases b <;> simp only [Bool.not_true, Bool.not_false] at * <;> omega

private theorem total_start {b : Bool} {w : Word} (h : Starts b w) : 2 ≤ Total w := by
  have e := total_even w
  have p : 0 < oddRow b true w := by
    cases w with
    | nil => simp [Starts] at h
    | cons a u =>
      simp [Starts] at h
      subst a
      simp [oddRow]
      omega
  unfold Total at *
  cases b <;> omega

theorem total_two_iff {u v : Word} (h : Joint u v) :
    Total (u ++ v) = 2 ↔ Total u = 2 ∧ Total v = 2 := by
  have he := total_append h
  obtain ⟨b, hu, hv⟩ := h
  have hl := total_start (show Starts b u.reverse by simpa [Ends, Starts] using hu)
  rw [total_reverse] at hl
  have hr := total_start hv
  omega

end Seaweed
