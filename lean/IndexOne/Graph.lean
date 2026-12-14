import IndexOne.Check

/-! # Connectivity, symmetries and factorization at opposite consecutive cuts

At a joint the left and right subgraphs share just one vertex. The invariant
colourings restrict to each subgraph, and compatible colourings glue. This
proves connectivity in both directions without choosing a traversal.
-/
namespace Seaweed

variable {u v w : Word} {r : Bool} {i : Nat}

private theorem left_run_le (r : Bool) (w : Word) (i : Nat) :
    run r (w.take i).reverse ≤ i := by
  have := run_le r (w.take i).reverse
  rw [List.length_reverse, List.length_take] at this
  omega

private theorem run_starts (h : Starts r w) : run r w = 0 := by
  rcases List.head?_eq_some_iff.mp h with ⟨t, rfl⟩
  simp [run]

private theorem run_append_starts (u : Word) (h : Starts r v) :
    run r (u ++ v) = run r u := by
  induction u with
  | nil => simpa [run] using run_starts h
  | cons a t ih => simp [run, ih]

private theorem run_append_ends (v : Word) (h : Ends r u) :
    run r (u ++ v) = run r u := by
  rcases List.getLast?_eq_some_iff.mp h with ⟨t, rfl⟩
  clear h
  induction t with
  | nil => simp [run]
  | cons a t ih => simp only [List.cons_append, run] at *; rw [ih]

private theorem revAt_left (h : Joint u v) (hi : i ≤ u.length) (hs : i < u.length ∨ Starts r v) :
    revAt r (u ++ v) i = revAt r u i := by
  unfold revAt
  rw [List.take_append_of_le_length hi, List.drop_append_of_le_length hi]
  by_cases hv : Starts r v
  · rw [run_append_starts _ hv]
  rcases h with ⟨b, heb, hsb⟩
  have : b = r := by
    apply Classical.byContradiction; intro hn
    have he : (!b) = r := by cases b <;> cases r <;> simp_all
    exact hv (he ▸ hsb)
  subst b
  have ht : Ends r (u.drop i) := by
    unfold Ends
    rw [List.getLast?_drop, if_neg (Nat.not_le.mpr (hs.resolve_right hv))]
    exact heb
  rw [run_append_ends _ ht]

private theorem revAt_right (h : Joint u v) (r : Bool) (i : Nat)
    (hs : 0 < i ∨ Ends r u) :
    revAt r (u ++ v) (u.length + i) = u.length + revAt r v i := by
  have hrun : run r ((v.take i).reverse ++ u.reverse) = run r (v.take i).reverse := by
    by_cases hu : Ends r u
    · apply run_append_starts
      simpa [Starts, Ends] using hu
    rcases h with ⟨b, heb, hsb⟩
    have : (!b) = r := by
      have hn : b ≠ r := by rintro rfl; exact hu heb
      cases b <;> cases r <;> simp_all
    rw [this] at hsb
    apply run_append_ends
    unfold Ends
    rw [List.getLast?_reverse, List.head?_take, if_neg (Nat.ne_of_gt (hs.resolve_right hu))]
    exact hsb
  unfold revAt
  rw [List.take_append, List.drop_append, List.reverse_append, hrun]
  have := left_run_le r v i
  omega

private def Invar (w : Word) (f : Nat → Bool) :=
  ∀ r i, i ≤ w.length → f (revAt r w i) = f i

private theorem invar_append (h : Joint u v) (f : Nat → Bool) :
    Invar (u ++ v) f ↔ Invar u f ∧ Invar v (fun i => f (u.length + i)) := by
  constructor
  · intro hf
    constructor
    · intro r i hi
      by_cases hs : i < u.length ∨ Starts r v
      · rw [← revAt_left h hi hs]
        apply hf
        rw [List.length_append]
        omega
      · rcases h with ⟨b, heb, hsb⟩
        have : b = r := by
          apply Classical.byContradiction; intro hn
          have he : (!b) = r := by cases b <;> cases r <;> simp_all
          exact hs (.inr (he ▸ hsb))
        subst b
        have he : i = u.length := by apply Classical.byContradiction; intro hn; exact hs (.inl (by omega))
        have hr : Starts r u.reverse := by simpa [Starts, Ends] using heb
        simp [he, revAt, run_starts hr, run]
    · intro r i hi
      change f (u.length + revAt r v i) = f (u.length + i)
      by_cases hs : 0 < i ∨ Ends r u
      · rw [← revAt_right h r i hs]
        apply hf
        rw [List.length_append]
        omega
      · rcases h with ⟨b, heb, hsb⟩
        have : (!b) = r := by
          have hn : b ≠ r := by rintro rfl; exact hs (.inr heb)
          cases b <;> cases r <;> simp_all
        rw [this] at hsb
        have he : i = 0 := by apply Classical.byContradiction; intro hn; exact hs (.inl (by omega))
        simp [he, revAt, run_starts hsb, run]
  · rintro ⟨hl, hr⟩ r i hi
    rw [List.length_append] at hi
    by_cases hlt : i < u.length
    · rw [revAt_left h (Nat.le_of_lt hlt) (.inl hlt)]
      exact hl _ _ (Nat.le_of_lt hlt)
    by_cases hs : u.length < i ∨ Ends r u
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hlt)
      rw [revAt_right h r j (hs.imp_left (by omega))]
      exact hr _ _ (by omega)
    · have he : Starts r v := by
        rcases h with ⟨b, heb, hsb⟩
        have hn : b ≠ r := by rintro rfl; exact hs (.inr heb)
        have : (!b) = r := by cases b <;> cases r <;> simp_all
        exact this ▸ hsb
      have hi' : i ≤ u.length := by apply Classical.byContradiction; intro hn; exact hs (.inl (by omega))
      rw [revAt_left h hi' (.inr he)]
      exact hl _ _ hi'

theorem connected_append (h : Joint u v) : Connected (u ++ v) ↔ Connected u ∧ Connected v := by
  constructor
  · intro hc
    constructor
    · intro f hf i hi
      let g := fun j => f (min j u.length)
      have hg : Invar (u ++ v) g := by
        rw [invar_append h]
        constructor
        · intro r j hj
          simpa [g, Nat.min_eq_left (revAt_le r u hj), Nat.min_eq_left hj] using hf r j hj
        · intro r j _
          simp [g, Nat.min_eq_right (Nat.le_add_right _ _)]
      simpa [g, Nat.min_eq_left hi] using hc g hg i (by rw [List.length_append]; omega)
    · intro f hf i hi
      let g := fun j => f (j - u.length)
      have hg : Invar (u ++ v) g := by
        rw [invar_append h]
        constructor
        · intro r j hj
          simp [g, Nat.sub_eq_zero_of_le (revAt_le r u hj), Nat.sub_eq_zero_of_le hj]
        · intro r j hj
          simpa [g, Nat.add_sub_cancel_left] using hf r j hj
      simpa [g, Nat.add_sub_cancel_left] using hc g hg (u.length+i) (by rw [List.length_append]; omega)
  · rintro ⟨hu, hv⟩ f hf i hi
    obtain ⟨hl, hr⟩ := (invar_append h f).mp hf
    by_cases he : i ≤ u.length
    · exact hu f hl _ he
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge he)
      rw [List.length_append] at hi
      exact (hv (fun j => f (u.length + j)) hr j (by omega)).trans (hu f hl _ (by omega))

private theorem run_swap (r : Bool) (w : Word) : run r (swap w) = run (!r) w := by
  unfold swap
  induction w with
  | nil => simp [run]
  | cons a w ih =>
    cases a with
    | none => simp [run, ih]
    | some b => cases b <;> cases r <;> simp [run, ih]

theorem revAt_swap (r : Bool) (w : Word) (i : Nat) :
    revAt r (swap w) i = revAt (!r) w i := by
  unfold revAt swap
  rw [← List.map_take, ← List.map_drop, ← List.map_reverse]
  rw [show run r (((w.take i).reverse).map (Option.map Bool.not)) = _ from run_swap r _,
      show run r ((w.drop i).map (Option.map Bool.not)) = _ from run_swap r _]

theorem connected_swap (w : Word) : Connected (swap w) ↔ Connected w := by
  have hlen : (swap w).length = w.length := by simp [swap]
  unfold Connected
  rw [hlen]
  constructor
  · intro hc f hf
    apply hc f
    intro r i hi
    rw [revAt_swap]
    exact hf _ _ hi
  · intro hc f hf
    apply hc f
    intro r i hi
    simpa [revAt_swap] using hf (!r) i hi

theorem revAt_reverse (r : Bool) (hi : i ≤ w.length) :
    revAt r w.reverse i = w.length - revAt r w (w.length - i) := by
  unfold revAt
  rw [List.take_reverse, List.drop_reverse, List.reverse_reverse]
  have hl := left_run_le r w (w.length - i)
  have hr := run_le r (w.drop (w.length - i))
  rw [List.length_drop] at hr
  omega

private theorem connected_reverse_intro (h : Connected w) : Connected w.reverse := by
  intro f hf i hi
  rw [List.length_reverse] at hi
  let g := fun j => f (w.length - j)
  have hg : Invar w g := by
    intro r j hj
    have hx := hf r (w.length - j) (by rw [List.length_reverse]; omega)
    rw [revAt_reverse r (by omega), Nat.sub_sub_self hj] at hx
    exact hx
  have h₁ := h g hg (w.length - i) (by omega)
  have h₂ := h g hg w.length (Nat.le_refl _)
  simpa [g, Nat.sub_sub_self hi] using h₁.trans h₂.symm

theorem connected_reverse (w : Word) : Connected w.reverse ↔ Connected w := by
  constructor
  · intro hc
    simpa using connected_reverse_intro hc
  · exact connected_reverse_intro

end Seaweed
