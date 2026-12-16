import IndexOne

/-!
# Independent statement check on the type A result

Only the ambient trace, matrix multiplication, the cuts and block
reversal are used in the problem. There is no Lie index or root system
in its statement. The functional is even allowed to live on *all*
matrices, since every functional on a subspace extends.
-/
namespace A230439
open Seaweed Seaweed.Standard.Line Module
variable (K : Type) [Field K] [CharZero K] {r : ℕ}

abbrev Square (K : Type) (r : ℕ) := Matrix (Fin (r+1)) (Fin (r+1)) K

def allowed (a b : Fin r → Bool) (x : Square K r) : Prop :=
  x.trace = 0 ∧
  (∀ i j : Fin (r+1), blockNo (r := r) a j < blockNo (r := r) a i → x i j = 0) ∧
  (∀ i j : Fin (r+1), blockNo (r := r) b i < blockNo (r := r) b j → x i j = 0)

def hasWitness (a b : Fin r → Bool) : Prop :=
  ∃ f : Dual K (Square K r), ∀ x : Square K r, allowed K a b x →
    (∀ y : Square K r, allowed K a b y → f (x*y-y*x) = 0) → x = 0

omit [CharZero K] in
theorem pattern_iff (a b : Fin r → Bool) (x : Square K r) :
    x ∈ intersection K (r := r) a b ↔ allowed K a b x := by
  rw [intersection,LieSubalgebra.mem_inf,mem_upperParabolic,mem_lowerParabolic,allowed]
  tauto

theorem witness_iff (a b : Fin r → Bool) :
    hasWitness K a b ↔ ∀ i j : ℕ, i < r+1 → j < r+1 → ∃ k : ℕ,
      (reverseBlock (List.ofFn a) ∘ reverseBlock (List.ofFn b))^[k] i = j := by
  let q := intersection K (r := r) a b
  change hasWitness K a b ↔ IndexOne (n := r+1) a b
  rw [← parabolic_orbit K (r := r) a b]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨q.toSubmodule.dualRestrict f,?_⟩
    intro x hx
    apply Subtype.ext
    exact h x.val ((pattern_iff K a b _).mp x.property)
      (fun y hy => hx ⟨y,(pattern_iff K a b y).mpr hy⟩)
  · rintro ⟨g,h⟩
    obtain ⟨f,hf⟩ := (show Function.Surjective q.toSubmodule.dualRestrict from
      LinearMap.dualMap_surjective_iff.mpr q.toSubmodule.injective_subtype) g
    subst g
    refine ⟨f,fun x hx he => ?_⟩
    let u : q := ⟨x,(pattern_iff K a b x).mpr hx⟩
    have hu : u = 0 := h u (fun y => he y.val ((pattern_iff K a b _).mp y.property))
    exact congrArg Subtype.val hu

theorem count (r : ℕ) :
    Nat.card {p : (Fin r → Bool) × (Fin r → Bool) // hasWitness K p.1 p.2} =
      indexOnePairs (r+1) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun p => witness_iff K p.1 p.2)

#print axioms A230439.witness_iff
#print axioms A230439.count

end A230439
