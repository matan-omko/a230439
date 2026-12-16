import IndexOne.CascadeA

/-!
# Type A in its natural rank

Remove the last coordinate by choosing a representative of each class
modulo constants. Differences ending at the last coordinate become pins.
The isomorphism of solution spaces below proves rank preservation over
an arbitrary field, even when its characteristic divides r+1.
-/

noncomputable section
namespace Seaweed.CascadeA
open Cascade Module
variable {r : ℕ}

/-- A row with no signs or pins. -/
def Pure (s : Row (Fin (r+1))) : Prop :=
  ∀ e ∈ s, ∃ i j, e = Atom.same i j

private theorem pureAux {n d : ℕ} (xs : List ℕ) :
    Pure (rowAt (n+1) d xs 0 false) := by
  induction xs generalizing d with
  | nil =>
    rw [rowAt]
    rintro e ⟨i,ha,hb,_⟩
    omega
  | cons a xs ih =>
    rw [rowAt]
    rintro e (⟨i,j,_,_,_,rfl⟩ | h)
    · exact ⟨i,j,by simp [edge]⟩
    · exact ih e h

theorem pure_row (a : Composition (r+1)) : Pure (row a) := pureAux _

/-- Project difference constraints along the line of constants. -/
def project (s : Row (Fin (r+1))) : Row (Fin r) :=
  {e | match e with
       | .same i j => .same i.castSucc j.castSucc ∈ s
       | .pin i => .same i.castSucc (Fin.last r) ∈ s ∨ .same (Fin.last r) i.castSucc ∈ s
       | .opp _ _ => False}

theorem project_union (s t : Row (Fin (r+1))) : project (s ∪ t) = project s ∪ project t := by
  ext e
  cases e <;> simp only [project, Set.mem_setOf_eq, Set.mem_union] <;> tauto

def projected (r : ℕ) (a : Composition (r+1)) : Row (Fin r) := project (row a)

variable {K : Type} [Field K]

def diffs (w : Fin (r+1) → K) (i : Fin r) := w i.castSucc - w (Fin.last r)

theorem valid_diffs {s : Row (Fin (r+1))} (hs : Pure s) (w : Fin (r+1) → K) :
    Valid (project s) (diffs w) ↔ Valid s w := by
  constructor
  · intro h e he
    obtain ⟨i,j,rfl⟩ := hs e he
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rfl
    · rename_i j
      exact (sub_eq_zero.mp (h (.pin j) (Or.inr he) :
        w j.castSucc - w (Fin.last r) = 0)).symm
    · rename_i i
      exact sub_eq_zero.mp (h (.pin i) (Or.inl he) :
        w i.castSucc - w (Fin.last r) = 0)
    · rename_i i j
      exact sub_left_inj.mp (h (.same i j) he :
        w i.castSucc - w (Fin.last r) = w j.castSucc - w (Fin.last r))
  · intro h e he
    cases e with
    | pin i =>
      change w i.castSucc - w (Fin.last r) = 0
      apply sub_eq_zero.mpr
      rcases he with h₁ | h₂
      · exact h _ h₁
      · exact Eq.symm (h _ h₂)
    | same i j => exact sub_left_inj.mpr (h _ he)
    | opp i j => exact False.elim he

private def addBack (x : Fin r → K) (a : K) : Fin (r+1) → K :=
  Fin.lastCases (motive := fun _ => K) a (fun i => x i + a)

private theorem diffs_back (x : Fin r → K) (a : K) : diffs (addBack x a) = x := by
  funext i
  simp [diffs,addBack]

variable (K : Type) [Field K]

/-- Every solution on the full row is a solution modulo constants plus
one freely chosen scalar. -/
def splitConstants {s : Row (Fin (r+1))} (hs : Pure s) :
    (span K s).dualCoannihilator ≃ₗ[K] ((span K (project s)).dualCoannihilator × K) where
  toFun w := (⟨diffs w.val,(valid_iff K _).mp
    ((valid_diffs hs _).mpr ((valid_iff K _).mpr w.property))⟩,w.val (Fin.last r))
  invFun v := ⟨addBack v.1.val v.2,by
    rw [← valid_iff K,← valid_diffs hs,diffs_back,valid_iff K]
    exact v.1.property⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    induction i using Fin.lastCases <;> simp [addBack,diffs]
  right_inv v := by
    refine Prod.ext (Subtype.ext (diffs_back _ _)) ?_
    simp [addBack]
  map_add' w v := by
    refine Prod.ext (Subtype.ext ?_) rfl
    funext i
    simp [diffs]
    ring
  map_smul' a w := by
    refine Prod.ext (Subtype.ext ?_) rfl
    funext i
    simp [diffs,mul_sub]

theorem project_rank {s : Row (Fin (r+1))} (hs : Pure s) :
    rk K (project s) = rk K s := by
  have he := (splitConstants K hs).finrank_eq
  have h₁ := Subspace.finrank_add_finrank_dualCoannihilator_eq (span K s)
  have h₂ := Subspace.finrank_add_finrank_dualCoannihilator_eq (span K (project s))
  rw [finrank_prod,finrank_self] at he
  rw [finrank_pi,Fintype.card_fin] at h₁ h₂
  unfold rk
  omega

theorem projected_rank (a : Composition (r+1)) : rk K (projected r a) = rk K (row a) :=
  project_rank K (pure_row a)

theorem projected_joint (a b : Composition (r+1)) :
    jointRank K (projected r) a b = jointRank K (row (r := r)) a b := by
  unfold jointRank projected
  rw [← project_union]
  exact project_rank K (by
    rintro e (ha|hb)
    · exact pure_row a e ha
    · exact pure_row b e hb)

theorem projected_shift (a b : Composition (r+1)) :
    idx K (projected r) a b + 1 = idx K (row (r := r)) a b := by
  have hl := (rank_bounds K (projected r) a b).1
  rw [Fintype.card_fin,projected_joint] at hl
  simp only [idx,Profile.indexValue,Function.comp_apply,projected_joint K,projected_rank K,
    Fintype.card_fin]
  omega

theorem projected_zero_field (a b : Composition (r+1)) :
    idx K (projected r) a b = 0 ↔ IndexOne (n := r+1) a b := by
  rw [← idx_one K,← projected_shift]
  omega

theorem projected_zero (a b : Composition (r+1)) :
    idx ℚ (projected r) a b = 0 ↔ IndexOne (n := r+1) a b :=
  projected_zero_field ℚ a b

end Seaweed.CascadeA
