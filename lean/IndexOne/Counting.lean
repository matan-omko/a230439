import IndexOne.Base
import IndexOne.Paths
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Vector
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting by the first joint

The only geometric inputs used here are the gluing law and the two symmetries.
A joint is a boundary between consecutive nonempty cut labels of opposite colors.
For every reducible word exactly one joint has an irreducible left factor.
-/

namespace Seaweed
noncomputable section

abbrev AtLength (P : Word → Prop) (n : ℕ) := {w : Word // w.length = n ∧ P w}

instance finite_AtLength (P : Word → Prop) (n : ℕ) : Finite (AtLength P n) :=
  Finite.of_injective (β := List.Vector Letter n) (fun w : AtLength P n => (⟨w.val, w.property.1⟩ : List.Vector Letter n))
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)

theorem count_mono {P Q : Word → Prop} (h : ∀ w, P w → Q w) (n : ℕ) :
    count P n ≤ count Q n := by
  change Nat.card (AtLength P n) ≤ Nat.card (AtLength Q n)
  exact Nat.card_le_card_of_injective
    (fun w => ⟨w.val, w.property.1, h _ w.property.2⟩)
    (fun _ _ e => Subtype.ext (Subtype.mk.inj e))

theorem count_congr {P Q : Word → Prop} (h : ∀ w, P w ↔ Q w) (n : ℕ) :
    count P n = count Q n := by
  rw [show P = Q from funext fun w => propext (h w)]

theorem count_invol {P Q : Word → Prop} (f : Word → Word)
    (inv : Function.Involutive f) (len : ∀ w, (f w).length = w.length)
    (h : ∀ w, P (f w) ↔ Q w) (n : ℕ) :
    count P n = count Q n := by
  refine Nat.card_congr (α := AtLength P n) (β := AtLength Q n) ?_
  exact {
    toFun := fun x => ⟨f x.val, (len _).trans x.property.1,
       (h _).mp (by rw [inv]; exact x.property.2)⟩
    invFun := fun x => ⟨f x.val, (len _).trans x.property.1, (h _).mpr x.property.2⟩
    left_inv := fun x => Subtype.ext (inv x.val)
    right_inv := fun x => Subtype.ext (inv x.val) }

namespace FirstJoint

variable {u v x y : Word}

lemma left_nonempty (j : Joint u v) : u ≠ [] := by
  rintro rfl
  simp [Joint, Ends] at j

lemma right_nonempty (j : Joint u v) : v ≠ [] := by
  rintro rfl
  simp [Joint, Starts] at j

lemma starts_append (b : Bool) (hu : u ≠ []) (v : Word) :
    Starts b (u ++ v) ↔ Starts b u := by
  cases u with
  | nil => contradiction
  | cons => rfl

lemma joint_append (u : Word) (hv : v ≠ []) (y : Word) :
    Joint u (v ++ y) ↔ Joint u v := by
  simp only [Joint, starts_append _ hv]

lemma ends_unique {b d : Bool} (h : Ends b u) (k : Ends d u) : b = d :=
  Option.some.inj (Option.some.inj (h.symm.trans k))

/-- A reducible word admits a split with an irreducible first piece. -/
theorem exists_split (w : Word) (h : ¬ Irred w) :
    ∃ u v, w = u ++ v ∧ Irred u ∧ Joint u v := by
  unfold Irred at h
  push_neg at h
  obtain ⟨u, v, hw, hj⟩ := h
  by_cases hu : Irred u
  · exact ⟨u, v, hw, hu, hj⟩
  · have hlt : u.length < w.length := by
      rw [hw, List.length_append]
      exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil (right_nonempty hj))
    obtain ⟨x, y, eq, hx, j⟩ := exists_split u hu
    exact ⟨x, y ++ v, by rw [hw, eq, List.append_assoc], hx,
      (joint_append _ (right_nonempty j) _).mpr j⟩
termination_by w.length

/-- A joint with irreducible left factor is necessarily the first joint. -/
theorem unique_split (eq : u ++ v = x ++ y)
    (iu : Irred u) (j : Joint u v) (ix : Irred x) (k : Joint x y) :
    u = x ∧ v = y := by
  rcases List.append_eq_append_iff.mp eq with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · by_cases ht : t = []
    · simp [ht]
    · exact (ix _ _ rfl ((joint_append _ ht _).mp j)).elim
  · by_cases ht : t = []
    · simp [ht]
    · exact (iu _ _ rfl ((joint_append _ ht _).mp k)).elim

/- An optional condition on the first letter can be carried through a split. -/
variable (C : Word → Prop)
variable (glue : ∀ {u v : Word}, Joint u v → (Path (u ++ v) ↔ Path u ∧ Path v))
variable (prefix_cond : ∀ u v, u ≠ [] → (C (u ++ v) ↔ C u))

abbrev leftPart (C : Word → Prop) (b : Bool) (w : Word) :=
  Path w ∧ Irred w ∧ C w ∧ Ends b w

abbrev startPart (b : Bool) (w : Word) := Path w ∧ Starts b w

abbrev Data (C : Word → Prop) (n : ℕ) :=
  AtLength (fun w => Path w ∧ Irred w ∧ C w) n ⊕
  (Σ i : Fin (n + 1), Σ b : Bool,
    AtLength (leftPart C b) i.val × AtLength (startPart (!b)) (n - i.val))

include glue prefix_cond in
def assemble (n : ℕ) : Data C n → AtLength (fun w => Path w ∧ C w) n
  | .inl w => ⟨w.val, w.property.1, w.property.2.1, w.property.2.2.2⟩
  | .inr ⟨i,b,u,v⟩ =>
    have hj : Joint u.val v.val := ⟨b, u.property.2.2.2.2, v.property.2.2⟩
    ⟨u.val ++ v.val, by rw [List.length_append, u.property.1, v.property.1]; omega,
      (glue hj).mpr ⟨u.property.2.1,v.property.2.1⟩,
      (prefix_cond _ _ (left_nonempty hj)).mpr u.property.2.2.2.1⟩

theorem assemble_bijective (n : ℕ) : Function.Bijective (assemble C glue prefix_cond n) := by
  constructor
  · intro a b h
    have eq := congrArg Subtype.val h
    rcases a with a | ⟨i,c,u,v⟩ <;> rcases b with b | ⟨j,d,x,y⟩
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (a.property.2.2.1 _ _ eq ⟨d,x.property.2.2.2.2,y.property.2.2⟩).elim
    · exact (b.property.2.2.1 _ _ eq.symm ⟨c,u.property.2.2.2.2,v.property.2.2⟩).elim
    · obtain ⟨hu, hv⟩ := unique_split (u := u.val) (v := v.val) (x := x.val) (y := y.val)
        eq u.property.2.2.1 ⟨c,u.property.2.2.2.2,v.property.2.2⟩
        x.property.2.2.1 ⟨d,x.property.2.2.2.2,y.property.2.2⟩
      have hij : i = j := Fin.ext (u.property.1.symm.trans ((congrArg List.length hu).trans x.property.1))
      have hcd : c = d := ends_unique (u := u.val) u.property.2.2.2.2 (hu.symm ▸ x.property.2.2.2.2)
      subst j d
      have hux : u = x := Subtype.ext hu
      have hvy : v = y := Subtype.ext hv
      subst x y
      rfl
  · rintro ⟨w, hn, hp, hc⟩
    by_cases h : Irred w
    · exact ⟨.inl ⟨w,hn,hp,h,hc⟩,rfl⟩
    obtain ⟨u,v,rfl,hu,j⟩ := exists_split w h
    obtain ⟨pu,pv⟩ := (glue j).mp hp
    have cu := (prefix_cond _ _ (left_nonempty j)).mp hc
    obtain ⟨b,eu,sv⟩ := j
    rw [List.length_append] at hn
    exact ⟨.inr ⟨⟨u.length, by omega⟩,b,⟨u,rfl,pu,hu,cu,eu⟩,⟨v,by simp; omega,pv,sv⟩⟩,rfl⟩

include glue prefix_cond in
theorem count_split (n : ℕ) :
    count (fun w => Path w ∧ C w) n =
    count (fun w => Path w ∧ Irred w ∧ C w) n +
      ∑ i ∈ Finset.range (n+1), ∑ b : Bool,
        count (leftPart C b) i * count (startPart (!b)) (n-i) := by
  have h := Nat.card_congr (Equiv.ofBijective _ (assemble_bijective C glue prefix_cond n))
  unfold Data at h
  rw [Nat.card_sum, Nat.card_sigma] at h
  simp only [Nat.card_sigma, Nat.card_prod] at h
  rw [← Fin.sum_univ_eq_sum_range]
  exact h.symm

theorem swap_invol : Function.Involutive swap := by
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [swap] at ih ⊢ <;> exact ih

lemma starts_swap (b : Bool) (w : Word) : Starts b (swap w) ↔ Starts (!b) w := by
  unfold Starts swap
  rw [List.head?_map]
  cases w.head? with
  | none => simp
  | some a => cases a <;> simp

lemma ends_swap (b : Bool) (w : Word) : Ends b (swap w) ↔ Ends (!b) w := by
  unfold Ends swap
  rw [List.getLast?_map]
  cases w.getLast? with
  | none => simp
  | some a => cases a <;> simp

lemma irreducible_swap (w : Word) : Irred (swap w) ↔ Irred w := by
  have h : ∀ a, Irred a → Irred (swap a) := by
    rintro a ha u v eq ⟨b, hu, hv⟩
    apply ha (swap u) (swap v)
    · rw [← swap_invol a, eq]
      exact List.map_append
    · exact ⟨!b, (ends_swap _ _).mpr (by simpa), (starts_swap _ _).mpr (by simpa)⟩
  exact ⟨fun hw => swap_invol w ▸ h _ hw, h w⟩

lemma irreducible_reverse (w : Word) : Irred w.reverse ↔ Irred w := by
  have h : ∀ a : Word, Irred a → Irred a.reverse := by
    rintro a ha u v eq ⟨b, hu, hv⟩
    apply ha v.reverse u.reverse
    · rw [← List.reverse_reverse a, eq, List.reverse_append]
    · exact ⟨!b, by simpa [Ends, Starts] using hv, by simpa [Ends, Starts] using hu⟩
  exact ⟨fun hw => List.reverse_reverse w ▸ h _ hw, h w⟩

variable (sw : ∀ w, Path (swap w) ↔ Path w)
variable (rev : ∀ w : Word, Path w.reverse ↔ Path w)

include sw in
lemma start_count (b : Bool) (n : ℕ) : count (startPart b) n = V n := by
  cases b with
  | true => rfl
  | false =>
    apply count_invol swap swap_invol (fun _ => List.length_map _)
    intro w
    simp only [startPart, sw, starts_swap]
    rfl

include sw rev in
lemma end_count (b : Bool) (n : ℕ) : count (leftPart (fun _ => True) b) n = E n := by
  trans count (fun w => Path w ∧ Irred w ∧ Starts b w) n
  · apply count_invol List.reverse List.reverse_reverse (fun _ => List.length_reverse)
    intro w
    simp [leftPart, rev, irreducible_reverse, Ends, Starts]
  · cases b with
    | true => rfl
    | false =>
      apply count_invol swap swap_invol (fun _ => List.length_map _)
      intro w
      simp only [sw, irreducible_swap, starts_swap]
      rfl

lemma middle_count (n : ℕ) : (∑ b : Bool, count (leftPart (Starts true) b) n) = M n := by
  let f : (Σ b : Bool, AtLength (leftPart (Starts true) b) n) →
      AtLength (fun w => Path w ∧ Irred w ∧ Starts true w ∧ ∃ b, Ends b w) n :=
    fun ⟨b, w⟩ => ⟨w.val,w.property.1,w.property.2.1,w.property.2.2.1,
      w.property.2.2.2.1,⟨b,w.property.2.2.2.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨b, x⟩ ⟨d, y⟩ h
      have eq := congrArg Subtype.val h
      change x.val = y.val at eq
      have hbd : b = d :=
        ends_unique (u := x.val) x.property.2.2.2.2 (eq.symm ▸ y.property.2.2.2.2)
      subst d
      have hxy : x = y := Subtype.ext eq
      subst y
      rfl
    · rintro ⟨w, hw, hp, hi, hs, b, he⟩
      exact ⟨⟨b,⟨w,hw,hp,hi,hs,he⟩⟩, rfl⟩
  have h := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_sigma] at h
  exact h

include glue sw rev in
theorem f_identity (n : ℕ) :
    F n = G n + 2 * ∑ i ∈ Finset.range (n+1), E i * V (n-i) := by
  have h := count_split (fun _ => True) glue (fun _ _ _ => Iff.rfl) n
  simp only [and_true, end_count sw rev, start_count sw, Fintype.sum_bool, ← two_mul] at h
  rw [Finset.mul_sum]
  exact h

include glue sw in
theorem v_identity (n : ℕ) :
    V n = E n + ∑ i ∈ Finset.range (n+1), M i * V (n-i) := by
  have h := count_split (Starts true) glue (fun _ v hu => starts_append _ hu v) n
  simp only [start_count sw, ← Finset.sum_mul, middle_count] at h
  exact h

end FirstJoint
end
end Seaweed

namespace Seaweed

/-- All index-one pairs, split at their first joint if one exists. -/
theorem F_rec (n : ℕ) :
    F n = G n + 2 * ∑ i ∈ Finset.range (n+1), E i * V (n-i) :=
  FirstJoint.f_identity path_append path_swap path_reverse n

/-- The continuation after a joint, with row fixed by symmetry. -/
theorem V_rec (n : ℕ) :
    V n = E n + ∑ i ∈ Finset.range (n+1), M i * V (n-i) :=
  FirstJoint.v_identity path_append path_swap n

end Seaweed
