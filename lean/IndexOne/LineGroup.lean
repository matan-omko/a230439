import IndexOne.LineBase

/-! # Ordering positive and negative roots by their reversal layers -/
noncomputable section
namespace Seaweed.Standard.Line
open Family Seaweed.Classical
variable {r : ℕ}

theorem ungroup_bijective (p : Pair r) : Function.Bijective (ungroup p) := by
  constructor
  · intro u v
    rcases u with (a|a)|(a|a) <;> rcases v with (b|b)|(b|b) <;>
      simp only [ungroup,Sum.elim_inl,Sum.elim_inr,midEdge,offEdge,Sum.map_inl,
        Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] <;> try simp only [Subtype.val_inj,imp_self,IsEmpty.forall_iff,false_implies]
    all_goals
      intro he
      have ha := a.property
      rw [he] at ha
      have hb := b.property
      contradiction
  · rintro (x|x)
    · by_cases h : rev p.1 x.val.1 = x.val.2
      · exact ⟨.inl (.inl ⟨x,h⟩),rfl⟩
      · exact ⟨.inr (.inl ⟨x,h⟩),rfl⟩
    · by_cases h : rev p.2 x.val.1 = x.val.2
      · exact ⟨.inl (.inr ⟨x,h⟩),rfl⟩
      · exact ⟨.inr (.inr ⟨x,h⟩),rfl⟩

def grouped (p : Pair r) : Mids p ⊕ Offs p ≃ Signed p :=
  Equiv.ofBijective _ (ungroup_bijective p)

variable (K : Type) [Field K]

def normalize (f : V r → K) : Fin r → K := fun k => f k.castSucc - f (Fin.last r)

theorem coord_normalize (i : V r) (f : V r → K) :
    coord K r i.val (normalize K f) = f i - f (Fin.last r) := by
  by_cases h : i.val < r
  · rw [coord,dif_pos h]
    rfl
  have hi : i = Fin.last r := Fin.ext (by simp; omega)
  rw [coord,dif_neg h,hi,LinearMap.zero_apply,sub_self]

theorem root_normalize (i j : V r) (f : V r → K) :
    root K i j (normalize K f) = f i - f j := by
  rw [root,LinearMap.sub_apply,coord_normalize,coord_normalize]
  abel

theorem root_flip (i j : V r) : root K j i = -root K i j := (neg_sub _ _).symm

variable [CharZero K]
theorem root_injective {i j k l : V r} (hij : i ≠ j) (hkl : k ≠ l)
    (he : root K i j = root K k l) : i = k ∧ j = l := by
  have hf (f : V r → K) : f i - f j = f k - f l := by
    simpa only [root_normalize] using DFunLike.congr_fun he (normalize K f)
  have hi : i = k := by
    by_contra h
    have hh := hf (fun x => if i = x then 1 else 0)
    by_cases hl : i = l
    · simp only [ite_true,if_pos rfl,if_neg hij,if_neg h,if_pos hl] at hh
      have : (2 : K) = 0 := by linear_combination hh
      exact two_ne_zero this
    · simp [hij,h,hl] at hh
  subst k
  refine ⟨rfl, ?_⟩
  by_contra hn
  have h : j ≠ l := hn
  simpa [hij.symm,h] using hf (fun x => if j = x then 1 else 0)

def heightVec (r : ℕ) : Fin r → K := normalize K (fun i : V r => -(i.val : K))
omit [CharZero K] in
theorem eval_height (i j : V r) :
    root K i j (heightVec K r) = (((j.val : ℤ) - (i.val : ℤ) : ℤ) : K) := by
  rw [heightVec,root_normalize]
  simp
  ring

end Seaweed.Standard.Line
