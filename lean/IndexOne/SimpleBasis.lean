import IndexOne.SimpleRoots
import IndexOne.StandardSimpleBase

/-!
# Simple-root coordinates and the rank of separated rows
-/
noncomputable section
namespace Seaweed.Standard
open Module LinearMap Family Seaweed.Classical

def IndependentRow (X : Family) (r : ℕ) (a : Composition (r+1)) : Prop :=
  ∀ i j : Fin r, a i = false → a j = false → ¬ adjacent X r i j

def Separated (X : Family) (r : ℕ) (p : Pair r) : Prop :=
  IndependentRow X r p.1 ∧ IndependentRow X r p.2 ∧
    ∀ i : Fin r, p.1 i = false → p.2 i = true

def active (r : ℕ) (p : Pair r) : Set (Fin r) :=
  {i | p.1 i = false ∨ p.2 i = false}

variable (K : Type) [Field K] [NeZero (2 : K)] (X : Family) (r : ℕ)

omit [NeZero (2 : K)] in
theorem coord_val (i : Fin r) (v : Fin r → K) : coord K r i v = v i := by
  rw [coord,dif_pos i.isLt]
  rfl

def simpleSystem : (Fin r → K) →ₗ[K] (Fin r → K) := LinearMap.pi (simpleRoot K X r)

theorem simple_injective (hr : X.startsAt ≤ r) : Function.Injective (simpleSystem K X r) := by
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro v hv
  have hz (i : Fin r) : simpleRoot K X r i v = 0 := congrFun hv i
  have step (i : Fin r) (h : i.val+1 < r) : v i = v ⟨i.val+1,h⟩ := by
    have a := hz i
    rw [simpleRoot,if_neg (by omega),if_neg (by omega),sub_apply,coord_val,
      coord_val K r (⟨i.val+1,h⟩ : Fin r)] at a
    exact sub_eq_zero.mp a
  have last (i : Fin r) (h : i.val+1 = r) : v i = 0 := by
    have ht := hz i
    unfold simpleRoot at ht
    split at ht
    · rw [smul_apply,smul_eq_mul,coord_val] at ht
      exact (mul_eq_zero.mp ht).resolve_left (NeZero.ne _)
    split at ht
    · rename_i hd
      have htwo : 2 ≤ r := by rw [hd.1, startsAt] at hr; exact hr
      let j : Fin r := ⟨r-2,by omega⟩
      have hj : v j = v i := (step j (by dsimp [j];omega)).trans
        (congrArg v (Fin.ext (by dsimp [j];omega)))
      rw [add_apply,coord_val K r j,coord_val,hj,← two_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_left (NeZero.ne _)
    · rw [sub_apply,coord_val,h,show coord K r r = 0 from dif_neg (lt_irrefl _),
        zero_apply,sub_zero] at ht
      exact ht
  have aux (n : ℕ) (i : Fin r) (hi : r - i.val ≤ n) : v i = 0 := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      by_cases hh : i.val+1 = r
      · exact last i hh
      · rw [step i (by omega)]
        exact ih _ (by simp; omega)
  exact funext fun i => aux r i (Nat.sub_le _ _)

theorem simple_independent (hr : X.startsAt ≤ r) : LinearIndependent K (simpleRoot K X r) := by
  apply Fintype.linearIndependent_iff.mpr
  intro t ht j
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective.mp (simple_injective K X r hr))
    (fun i => if i = j then (1 : K) else 0)
  have he (i : Fin r) : simpleRoot K X r i v = if i = j then 1 else 0 := congrFun hv i
  have hh := congrArg (fun f : RootSpace K r => f v) ht
  simpa [LinearMap.sum_apply,he] using hh

theorem simple_dimension (hr : X.startsAt ≤ r) (s : Set (Fin r)) :
    finrank K (Submodule.span K (simpleRoot K X r '' s)) = Nat.card s := by
  classical
  have h : Set.range (simpleRoot K X r ∘ (Subtype.val : s → Fin r)) = simpleRoot K X r '' s := by
    rw [Set.range_comp,Subtype.range_coe]
  rw [← h, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card ((simple_independent K X r hr).comp _ Subtype.val_injective)

end Seaweed.Standard
