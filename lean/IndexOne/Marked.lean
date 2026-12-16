import Std

/-!
The word here is the gap word of the half-graph, with the short row
completed by singletons. The marks start at vertex m (numbering from 0).
An invariant colouring is constant on every component. Uniqueness of
extension from the marks says no component misses the marks, and existence
for every assignment says no component contains two marks.
-/

namespace Marked

abbrev Word := List (Option Bool)
variable (mirror : Bool → Word → Nat → Nat)
def Invar (w : Word) (f : Nat → Bool) :=
  ∀ r i, i ≤ w.length → f (mirror r w i) = f i

def Connected (w : Word) :=
  ∀ f, Invar mirror w f → ∀ i, i ≤ w.length → f i = f 0

def Rooted (w : Word) (m : Nat) : Prop :=
  (∀ f g, Invar mirror w f → Invar mirror w g →
    (∀ i, m ≤ i → i ≤ w.length → f i = g i) →
    ∀ i, i ≤ w.length → f i = g i) ∧
  (∀ f : Nat → Bool, ∃ g, Invar mirror w g ∧ ∀ i, m ≤ i → i ≤ w.length → g i = f i)

variable {u v : Word}
variable (revAt_le : ∀ (r : Bool) (w : Word) {i : Nat}, i ≤ w.length → mirror r w i ≤ w.length)
variable (splitInv : ∀ f, Invar mirror (u ++ v) f ↔
  Invar mirror u f ∧ Invar mirror v (fun i => f (u.length + i)))

include revAt_le splitInv

/-- Give the entire left factor the colour of the common vertex. -/
private theorem extend {f : Nat → Bool} (hf : Invar mirror v f) :
    Invar mirror (u ++ v) (fun i => f (i - u.length)) := by
  rw [splitInv]
  constructor
  · intro r i hi
    simp [Nat.sub_eq_zero_of_le (revAt_le r u hi), Nat.sub_eq_zero_of_le hi]
  · intro r i hi
    simpa only [Nat.add_sub_cancel_left] using hf r i hi

theorem rooted_append (m : Nat) :
    Rooted mirror (u ++ v) (u.length + m) ↔ Connected mirror u ∧ Rooted mirror v m := by
  constructor
  · rintro ⟨unique, exists_ext⟩
    refine ⟨?_, ?_, ?_⟩
    · intro f hf i hi
      let g := fun t => f (min t u.length)
      have hg : Invar mirror (u ++ v) g := by
        rw [splitInv]
        constructor
        · intro b t ht
          simpa [g, Nat.min_eq_left (revAt_le b u ht), Nat.min_eq_left ht] using hf b t ht
        · intro b t _
          simp [g, Nat.min_eq_right (Nat.le_add_right _ _)]
      have hc := unique g (fun _ => f u.length) hg (fun _ _ _ => rfl)
        (fun t ht _ => by simp only [g, Nat.min_eq_right (show u.length ≤ t by omega)])
      simpa only [g, Nat.min_eq_left hi, Nat.zero_min] using
        (hc i (by rw [List.length_append]; omega)).trans (hc 0 (Nat.zero_le _)).symm
    · intro f g hf hg eq i hi
      have h := unique _ _ (extend mirror revAt_le splitInv hf) (extend mirror revAt_le splitInv hg)
        (fun t ht ht' => eq (t-u.length) (by omega) (by rw [List.length_append] at ht'; omega))
        (u.length+i) (by rw [List.length_append]; omega)
      simpa only [Nat.add_sub_cancel_left] using h
    · intro f
      obtain ⟨g,hg,eq⟩ := exists_ext (fun i => f (i - u.length))
      refine ⟨_, ((splitInv g).mp hg).2, ?_⟩
      intro i hi hi'
      simpa only [Nat.add_sub_cancel_left] using
        eq (u.length+i) (by omega) (by rw [List.length_append]; omega)
  · rintro ⟨conn, unique, exists_ext⟩
    constructor
    · intro f g hf hg eq i hi
      obtain ⟨fl,fr⟩ := (splitInv f).mp hf
      obtain ⟨gl,gr⟩ := (splitInv g).mp hg
      have hr := unique _ _ fr gr
        (fun t ht ht' => eq (u.length+t) (by omega) (by rw [List.length_append]; omega))
      rw [List.length_append] at hi
      by_cases hu : i ≤ u.length
      · have h0 : f u.length = g u.length := by simpa using hr 0 (Nat.zero_le _)
        exact (conn f fl i hu).trans ((conn f fl _ (Nat.le_refl _)).symm.trans
          (h0.trans ((conn g gl _ (Nat.le_refl _)).trans (conn g gl i hu).symm)))
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hu)
        exact hr k (by omega)
    · intro f
      obtain ⟨g,hg,eq⟩ := exists_ext (fun i => f (u.length+i))
      refine ⟨_, extend mirror revAt_le splitInv hg, ?_⟩
      intro i hi hi'
      rw [List.length_append] at hi'
      simpa only [Nat.add_sub_of_le (show u.length ≤ i by omega)] using
        eq (i-u.length) (by omega) (by omega)

end Marked
