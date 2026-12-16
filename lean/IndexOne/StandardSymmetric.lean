import IndexOne.StandardCartan
import Mathlib.Analysis.RCLike.Basic

/-!
# Equal rows in the concrete matrix realization

A conjugate-transpose stable matrix Lie algebra over the reals or complexes
has a nondegenerate trace pairing. Each nonzero functional therefore has
a nonzero representing matrix, which belongs to its coadjoint stabilizer.
This rules out Frobenius algebras for every positive rank with equal rows.
-/
namespace Seaweed.Standard
noncomputable section
open Family Matrix Module

variable {K : Type} [RCLike K]

section TracePairing
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem trace_zero (a : Matrix n n K) (h : trace (a * aᴴ) = 0) : a = 0 := by
  have hsq (z : K) : RCLike.re (z * star z) = RCLike.normSq z := by
    simp [RCLike.star_def,RCLike.normSq_apply]
  have hz := congrArg RCLike.re h
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,map_sum,hsq,map_zero] at hz
  ext i j
  have hi : ∑ k, RCLike.normSq (a i k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => RCLike.normSq_nonneg _).mp hz i (Finset.mem_univ _)
  exact RCLike.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => RCLike.normSq_nonneg _).mp hi j (Finset.mem_univ _))

variable (q : LieSubalgebra K (Matrix n n K))

/-- Bilinear trace pairing restricted to a matrix Lie algebra. -/
def tracePair : LinearMap.BilinForm K q :=
  LinearMap.mk₂ K (fun a b : q => trace (a.val * b.val))
    (fun a b c => by
      change trace ((a.val + b.val) * c.val) = _
      rw [add_mul,trace_add])
    (fun t a b => by
      change trace ((t • a.val) * b.val) = _
      rw [smul_mul_assoc,trace_smul])
    (fun a b c => by
      change trace (a.val * (b.val + c.val)) = _
      rw [mul_add,trace_add])
    (fun t a b => by
      change trace (a.val * (t • b.val)) = _
      rw [mul_smul_comm,trace_smul])

theorem tracePair_nondegenerate (hc : ∀ a ∈ q, aᴴ ∈ q) : (tracePair q).Nondegenerate := by
  intro a ha
  exact Subtype.ext (trace_zero a.val (ha ⟨a.valᴴ,hc a.val a.property⟩))

/-- Cyclic invariance puts the representing matrix in its own stabilizer. -/
theorem tracePair_stabilizer (a : q) : a ∈ Kirillov.stabilizer (tracePair q a) := by
  rw [Kirillov.mem_stabilizer]
  intro b
  change trace (a.val * (a.val * b.val - b.val * a.val)) = 0
  rw [mul_sub,trace_sub,trace_mul_cycle' a.val b.val a.val,sub_self]

theorem not_frobenius_of_conjTranspose (hc : ∀ a ∈ q, aᴴ ∈ q)
    (hn : ∃ a : q, a ≠ 0) :
    ¬ ∃ f : Dual K q, (Kirillov.form f).Nondegenerate := by
  rintro ⟨f,hf⟩
  obtain ⟨a,ha⟩ := ((tracePair q).toDual (tracePair_nondegenerate q hc)).surjective f
  change tracePair q a = f at ha
  have hs := tracePair_stabilizer q a
  rw [ha,Kirillov.mem_stabilizer] at hs
  have h0 : a = 0 := hf a hs
  rw [h0,map_zero] at ha
  obtain ⟨b,hb⟩ := hn
  apply hb
  exact hf b (fun c => by rw [Kirillov.form_apply,← ha]; rfl)

end TracePairing


variable (K : Type) [RCLike K] (X : Family) (r : ℕ) (p : Pair r)

theorem diagonal_adjoint (i : Fin r) : (diagonal K X r i)ᴴ = diagonal K X r i := by
  ext a b
  simp [diagonal,unit,and_comm]

theorem positive_adjoint (i : Fin r) : (positive K X r i)ᴴ = (positive K X r i)ᵀ := by
  unfold positive
  split_ifs <;> ext a b <;> simp [unit]

/-- Equal rows exchange positive and negative generators under adjoint. -/
theorem conjTranspose_mem_equal (he : p.1 = p.2) (a : Mat K X r)
    (ha : a ∈ algebra K X r p) : aᴴ ∈ algebra K X r p := by
  unfold algebra at ha
  induction ha using LieSubalgebra.lieSpan_induction with
  | mem a ha =>
    rcases ha with ((⟨i,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩)
    · rw [diagonal_adjoint]
      exact diagonal_mem K X r p i
    · rw [positive_adjoint]
      apply negative_mem
      rw [← he]
      exact hi
    · change ((positive K X r i)ᵀ)ᴴ ∈ algebra K X r p
      rw [← positive_adjoint,conjTranspose_conjTranspose]
      apply positive_mem
      rw [he]
      exact hi
  | zero => rw [conjTranspose_zero]; exact (algebra K X r p).zero_mem
  | add a b _ _ ha hb =>
    rw [conjTranspose_add]
    exact (algebra K X r p).add_mem ha hb
  | smul t a _ ha =>
    rw [conjTranspose_smul]
    exact (algebra K X r p).smul_mem _ ha
  | lie a b _ _ ha hb =>
    rw [Ring.lie_def,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul]
    exact (algebra K X r p).lie_mem hb ha

theorem nonzero_of_pos (hr : 0 < r) : ∃ a : algebra K X r p, a ≠ 0 := by
  let i : Fin r := ⟨0,hr⟩
  refine ⟨⟨_,diagonal_mem K X r p i⟩,fun hz => ?_⟩
  exact (diagonal_independent K X r).ne_zero i (congrArg Subtype.val hz)

theorem not_frobenius_equal (hr : 0 < r) (he : p.1 = p.2) :
    ¬ Family.frobenius (family K) X r p :=
  not_frobenius_of_conjTranspose (algebra K X r p) (conjTranspose_mem_equal K X r p he)
    (nonzero_of_pos K X r p hr)

theorem index_pos_equal (hr : 0 < r) (he : p.1 = p.2) :
    0 < Family.lieIndex (family K) X r p := by
  apply Nat.pos_of_ne_zero
  rw [index_realization,ne_eq,Kirillov.index_zero_iff]
  exact not_frobenius_equal K X r p hr he

/-- For equal rows the rank expression is exactly the ambient rank. -/
theorem rank_equal (he : p.1 = p.2) : Family.index K X r p = r := by
  obtain ⟨a,b⟩ := p
  change a = b at he
  subst b
  exact index_same K X r a

/-- The executable test agrees with the matrix Lie algebra on this family
without invoking the general index formula. -/
theorem frobenius_iff_equal (hr : 0 < r) (hs : X.startsAt ≤ r) (he : p.1 = p.2) :
    Family.frobenius (family K) X r p ↔ Exec.test X r p = true := by
  rw [Family.executable K X r hs p,rank_equal K X r p he]
  exact iff_of_false (not_frobenius_equal K X r p hr he) (Nat.ne_of_gt hr)

end
end Seaweed.Standard
