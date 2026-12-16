import IndexOne.StandardSeparated

/-!
# Upper bound from active simple generators

Pair each selected root vector with its own Cartan direction. Choosing
one sign at every active node produces a nonsingular restriction of the
Kirillov form to twice as many directions. The brackets between selected
root vectors can be arbitrary.
-/

namespace Seaweed
open Module LinearMap

namespace Kirillov
variable {K L ι S : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [Fintype S]

/-- A zero diagonal block and identity off-diagonal block force rank at
least twice the block size, independently of the other diagonal block. -/
theorem index_bound_pairs [DecidableEq S] (f : Dual K L) (d x : S → L)
    (hd : ∀ i j, f ⁅d i,d j⁆ = 0)
    (hdx : ∀ i j, f ⁅d i,x j⁆ = if i = j then 1 else 0) :
    index K L + 2 * Fintype.card S ≤ finrank K L := by
  let z : S ⊕ S → L := Sum.elim d x
  have hli : LinearIndependent K (fun i => form f (z i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have he (v : L) :
        (∑ i, c (.inl i) * f ⁅d i,v⁆) + ∑ i, c (.inr i) * f ⁅x i,v⁆ = 0 := by
      have hv := LinearMap.congr_fun hc v
      simpa only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
        Fintype.sum_sum_type,z,Sum.elim_inl,Sum.elim_inr,form_apply,zero_apply] using hv
    have hxd (i j : S) : f ⁅x i,d j⁆ = -(if j = i then 1 else 0) := by
      rw [← lie_skew,map_neg,hdx]
    have hr (j : S) : c (.inr j) = 0 := by simpa [hd,hxd] using he (d j)
    rintro (j|j)
    · simpa [hr,hdx] using he (x j)
    · exact hr j
  have hle : Submodule.span K (Set.range fun i => form f (z i)) ≤ range (form f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_range_self (form f) _
  have he := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli,Fintype.card_sum] at he
  have hl := index_le f
  unfold stabilizer at hl
  have ht := (form f).finrank_range_add_finrank_ker
  omega

/-- Independent weights suffice. There is no commutation hypothesis on x. -/
theorem index_bound_weights (h : (ι → K) →ₗ[K] L) (x : S → L) (a : S ↪ ι)
    (hx : ∀ s, x s ≠ 0) (hact : ∀ u s, ⁅h u,x s⁆ = u (a s) • x s)
    (hh : ∀ u v, ⁅h u,h v⁆ = 0) :
    index K L + 2 * Fintype.card S ≤ finrank K L := by
  classical
  obtain ⟨f,hf⟩ := affine_functional x (affine_independent h x a hact hx)
  let d : S → L := fun i => h (fun j => if a i = j then 1 else 0)
  refine index_bound_pairs f d x (by intros; simp [d,hh]) ?_
  intro i j
  by_cases e : i = j <;> simp [d,hact,hf,e]

end Kirillov

namespace Standard
open Family

/-- The direct matrix realization, with no constraints on the two bit rows. -/
theorem generator_bound (K : Type) [Field K] [CharZero K] (X : Family) (r : ℕ)
    (hr : X.startsAt ≤ r) (p : Pair r) :
    Family.lieIndex (family K) X r p + 2 * Nat.card (active r p) ≤
      finrank K ↥(algebra K X r p) := by
  classical
  obtain ⟨h,_,hs,hw⟩ := cartan_coordinates K X r hr
  have hh (u : Fin r → K) : h (orient K p u) ∈ cartanSpan K X r :=
    hs ▸ LinearMap.mem_range_self h _
  have he : cartanSpan K X r ≤ (algebra K X r p).toSubmodule :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact diagonal_mem K X r p i)
  let H : (Fin r → K) →ₗ[K] algebra K X r p :=
    (h.comp (orient K p).toLinearMap).codRestrict _ (fun u => he (hh u))
  have hc (s : active r p) : chosen K X r p s ∈ algebra K X r p := by
    unfold chosen
    cases h' : p.1 s.val with
    | false => exact positive_mem K X r p _ h'
    | true => exact negative_mem K X r p _ (other_bit s h')
  let x : active r p → algebra K X r p := fun s => ⟨_,hc s⟩
  let a : active r p ↪ Fin r := ⟨Subtype.val,Subtype.val_injective⟩
  rw [index_realization,Nat.card_eq_fintype_card]
  exact Kirillov.index_bound_weights H x a
    (fun s h0 => chosen_ne K X r hr p s (congrArg Subtype.val h0))
    (fun u s => Subtype.ext (chosen_action K s h hs hw u))
    (fun u v => Subtype.ext (span_commute K X r _ _ (hh u) (hh v)))

end Standard
end Seaweed
