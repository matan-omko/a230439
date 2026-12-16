import IndexOne.CascadeLimitClassical

/-!
# A coroot test for the layers of a signed cascade

Each noncascade root belongs to the layer where it was removed.
The coroot for that layer has value one there, two at the cascade
root itself, and zero on later layers of that sign. Comparing the
earliest layer on the two sides of a root sum then forces both terms
to be the noncascade roots paired at that layer.
-/
namespace Seaweed.CascadeLimit
open Seaweed.Classical
noncomputable section
variable {K S O : Type} [Field K] {r : ℕ}

def layer (owner : O → S) : S ⊕ O → S := Sum.elim id owner

def units : S ⊕ O → ℕ
  | .inl _ => 2
  | .inr _ => 1

/-- A chain of signed root layers. The coroot constraint is one-sided:
there is no prescription for its values at earlier roots. -/
structure Chain (K : Type) [Field K] (r : ℕ) (S O : Type) where
  root : S ⊕ O → RootSpace K r
  distinct : Function.Injective root
  ht : S ⊕ O → ℤ
  regular : ∀ x, ht x ≠ 0
  heightVec : Fin r → K
  height : ∀ x, root x heightVec = (ht x : K)
  owner : O → S
  level : S → ℕ
  coroot : S → (Fin r → K)
  sameSide : ∀ x, 0 < ht (.inl (layer owner x)) ↔ 0 < ht x
  own : ∀ x, root x (coroot (layer owner x)) = (units x : K)
  later : ∀ c x, (0 < ht (.inl c) ↔ 0 < ht x) →
    level c ≤ level (layer owner x) → c ≠ layer owner x → root x (coroot c) = 0
  partner : Equiv.Perm O
  partnerSide : ∀ u, 0 < ht (.inr (partner u)) ↔ 0 < ht (.inr u)
  pair : ∀ u, root (.inr u) + root (.inr (partner u)) = root (.inl (owner u))

namespace Chain
variable [CharZero K] (D : Chain K r S O)

theorem ht_add {x y z : S ⊕ O} (h : D.root x + D.root y = D.root z) :
    D.ht x + D.ht y = D.ht z := by
  have he := congrArg (fun f : RootSpace K r => f D.heightVec) h
  simp only [LinearMap.add_apply,D.height,← Int.cast_add] at he
  exact Int.cast_injective he

theorem root_ne_zero (x : S ⊕ O) : D.root x ≠ 0 := by
  intro h
  have he := D.height x
  rw [h,LinearMap.zero_apply] at he
  exact D.regular x (Int.cast_eq_zero.mp he.symm)

private theorem units_pos (x : S ⊕ O) : 0 < units x := by cases x <;> simp [units]

private theorem hits (c : S) (x : S ⊕ O)
    (hs : 0 < D.ht (.inl c) ↔ 0 < D.ht x)
    (hl : D.level c ≤ D.level (layer D.owner x)) :
    ∃ n : ℕ, D.root x (D.coroot c) = (n : K) ∧ (0 < n ↔ c = layer D.owner x) ∧
      (c = layer D.owner x → n = units x) := by
  by_cases h : c = layer D.owner x
  · subst c
    exact ⟨units x, D.own x, iff_of_true (units_pos x) rfl, fun _ => rfl⟩
  · exact ⟨0, by simpa using D.later c x hs hl h, by simp [h], fun h' => (h h').elim⟩

private theorem no_earlier {x y : S ⊕ O} {c : S}
    (h : D.root x + D.root y = D.root (.inl c))
    (hx : 0 < D.ht (.inl c) ↔ 0 < D.ht x)
    (hy : 0 < D.ht (.inl c) ↔ 0 < D.ht y)
    (hxy : D.level (layer D.owner x) ≤ D.level (layer D.owner y)) :
    D.level c ≤ D.level (layer D.owner x) := by
  by_contra! hl
  let a := layer D.owner x
  have ha : 0 < D.ht (.inl a) ↔ 0 < D.ht (.inl c) := (D.sameSide x).trans hx.symm
  obtain ⟨n,hn,_⟩ := D.hits a y (ha.trans hy) hxy
  have he := congrArg (fun f : RootSpace K r => f (D.coroot a)) h
  have h0 := D.later a (.inl c) ha hl.le (show a ≠ c from ne_of_apply_ne D.level hl.ne)
  simp only [LinearMap.add_apply,h0,hn] at he
  rw [show D.root x (D.coroot a) = (units x : K) from D.own x,
    ← Nat.cast_add,Nat.cast_eq_zero] at he
  have hp := units_pos x
  omega

/-- A sum on one side of the Cartan cannot contribute at any other layer. -/
theorem classify {x y : S ⊕ O} {c : S}
    (h : D.root x + D.root y = D.root (.inl c))
    (hx : 0 < D.ht (.inl c) ↔ 0 < D.ht x)
    (hy : 0 < D.ht (.inl c) ↔ 0 < D.ht y) :
    ∃ u : O, x = .inr u ∧ y = .inr (D.partner u) ∧ c = D.owner u := by
  have hl : D.level c ≤ D.level (layer D.owner x) ∧
      D.level c ≤ D.level (layer D.owner y) := by
    rcases le_total (D.level (layer D.owner x)) (D.level (layer D.owner y)) with hxy|hyx
    · have he := D.no_earlier h hx hy hxy
      exact ⟨he,he.trans hxy⟩
    · have he := D.no_earlier ((add_comm ..).trans h) hy hx hyx
      exact ⟨he.trans hyx,he⟩
  obtain ⟨m,hm,hmp,hmu⟩ := D.hits c x hx hl.1
  obtain ⟨n,hn,hnp,hnu⟩ := D.hits c y hy hl.2
  have he := congrArg (fun f : RootSpace K r => f (D.coroot c)) h
  have hc : D.root (.inl c) (D.coroot c) = ((2 : ℕ) : K) := D.own (.inl c)
  simp only [LinearMap.add_apply,hc,hm,hn,← Nat.cast_add,Nat.cast_inj] at he
  have hx' : x ≠ .inl c := by
    rintro rfl
    exact D.root_ne_zero y (add_left_cancel (h.trans (add_zero _).symm))
  have hy' : y ≠ .inl c := by
    rintro rfl
    exact D.root_ne_zero x (add_right_cancel (h.trans (zero_add _).symm))
  have haux (z : S ⊕ O) (k : ℕ) (hz : z ≠ .inl c)
      (hp : 0 < k ↔ c = layer D.owner z) (hu : c = layer D.owner z → k = units z) : k ≤ 1 := by
    by_cases hk : 0 < k
    · have hh := hp.mp hk
      rw [hu hh]
      rcases z with a|v
      · exact (hz (congrArg Sum.inl hh.symm)).elim
      · exact le_rfl
    · omega
  have hm' := haux x m hx' hmp hmu
  have hn' := haux y n hy' hnp hnu
  have hcx := hmp.mp (by omega)
  rcases x with a|u
  · exact (hx' (congrArg Sum.inl hcx.symm)).elim
  change c = D.owner u at hcx
  subst c
  exact ⟨u,rfl,D.distinct (add_left_cancel (h.trans (D.pair u).symm)),rfl⟩

theorem classify_degree {x y : S ⊕ O} {c : S}
    (h : D.root x + D.root y = D.root (.inl c))
    (he : (D.ht (.inl c)).natAbs = (D.ht x).natAbs + (D.ht y).natAbs) :
    ∃ u : O, x = .inr u ∧ y = .inr (D.partner u) ∧ c = D.owner u := by
  have hh := D.ht_add h
  have hx := D.regular x
  have hy := D.regular y
  exact D.classify h (by omega) (by omega)

theorem degree_pair (u : O) :
    (D.ht (.inl (D.owner u))).natAbs =
      (D.ht (.inr u)).natAbs + (D.ht (.inr (D.partner u))).natAbs := by
  have h := D.ht_add (D.pair u)
  have h' := D.partnerSide u
  omega

end Chain
end
end Seaweed.CascadeLimit
