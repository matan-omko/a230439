import IndexOne.RankTransfer
import IndexOne.AProjectionRoots
import IndexOne.DRank
import IndexOne.Executable

/-!
# Four classical series from the cascade rank formula

Inputs are two arbitrary indicator rows, with true for an omitted simple
root. The formula uses spans of the original coordinate roots over K.
The mathematical identification with the index of a seaweed Lie algebra
is the Tauvel–Yu–Joseph theorem. It is not used in this module.
-/

noncomputable section
namespace Seaweed.Family
open Module
open scoped Classical

def rows (X : Family) (r : ℕ) : Rule r :=
  match X with
  | A => CascadeA.projected r
  | B | C => Classical.bc r
  | D => Classical.d r

variable (K : Type) [Field K]

def spans (X : Family) (r : ℕ) : Composition (r+1) → Classical.RootSpan K r :=
  match X with
  | A => Classical.spanA K r
  | B => Classical.spanB K r
  | C => Classical.spanC K r
  | D => Classical.spanD K r

/-- The classical rank expression, in rank r rather than vertex count. -/
def index (X : Family) (r : ℕ) (p : Pair r) : ℕ :=
  let S := spans K X r p.1
  let T := spans K X r p.2
  r + finrank K S + finrank K T - 2 * finrank K (S ⊔ T : Classical.RootSpan K r)

variable [NeZero (2 : K)]

theorem spans_eq (X : Family) (r : ℕ) (a : Composition (r+1)) :
    spans K X r a = Cascade.span K (X.rows r a) := by
  cases X with
  | A => exact Classical.spanA_eq K r a
  | B => exact Classical.spanB_eq K r a
  | C => exact Classical.spanC_eq K r a
  | D => exact Classical.spanD_eq K r a

private theorem arithmetic {r a b c : ℕ} (h : c ≤ r ∧ c ≤ a + b) :
    r + a + b - 2*c = r - c + (a + b - c) := by omega

theorem index_eq (X : Family) (r : ℕ) (p : Pair r) :
    index K X r p = Cascade.idx K (X.rows r) p.1 p.2 := by
  have hb := Cascade.rank_bounds K (X.rows r) p.1 p.2
  unfold index
  dsimp only
  rw [spans_eq K, spans_eq K, ← Cascade.span_union]
  simp only [Cascade.idx, Profile.indexValue, Cascade.jointRank,
    Cascade.rk, Function.comp_apply, Fintype.card_fin] at hb ⊢
  exact arithmetic hb

theorem index_invariant (X : Family) (r : ℕ) (p : Pair r) :
    index K X r p = index ℚ X r p := by
  rw [index_eq, index_eq, independent_field]

theorem complementary (X : Family) (r : ℕ) (p : Pair r) :
    index K X r p = 0 ↔ IsCompl (spans K X r p.1) (spans K X r p.2) := by
  rw [index_eq, spans_eq, spans_eq, Cascade.idx_zero_iff]

theorem bc_index (r : ℕ) (p : Pair r) : index K B r p = index K C r p := by
  rw [index_eq, index_eq]
  rfl

/-- No decomposition, reduction certificate or connectivity assumption on p. -/
theorem rank_test (X : Family) (r : ℕ) (hr : X.startsAt ≤ r) (p : Pair r) :
    index K X r p = 0 ↔ X.test r p := by
  rw [index_invariant, index_eq]
  cases X with
  | A => exact CascadeA.projected_zero p.1 p.2
  | B | C => exact Classical.bc_rank hr p
  | D => exact Classical.d_rank hr p

theorem executable (X : Family) (r : ℕ) (hr : X.startsAt ≤ r) (p : Pair r) :
    Exec.test X r p = true ↔ index K X r p = 0 := by
  rw [Exec.test_iff, rank_test K X r hr]

/-- One sequence for each index. Missing ranks have count zero. -/
def number (X : Family) : ℕ → ℕ → ℕ := X.tally (index ℚ X)

theorem field_tally (X : Family) : X.tally (index K X) = X.number := by
  have he : index K X = index ℚ X := funext fun r => funext (index_invariant K X r)
  rw [he]; rfl

theorem bc_number : B.number = C.number := by
  have he : index ℚ B = index ℚ C := funext fun r => funext (bc_index ℚ r)
  rw [number, number, he]; rfl

theorem number_zero (X : Family) : X.number 0 = X.rootCount :=
  X.tally_zero _ (rank_test ℚ X)

theorem number_model (X : Family) : X.number 0 = X.model.ordered :=
  X.number_zero.trans X.roots_eq

theorem number_exec (X : Family) : X.number 0 = Exec.total X :=
  X.number_zero.trans (Exec.total_eq X).symm

/-- A single positive integer recovers the entire distribution at rank r. -/
theorem all_indices (X : Family) (k r : ℕ) :
    X.number k r = if X.startsAt ≤ r then digit (X.rows r) k else 0 := by
  unfold number tally
  split
  · rename_i h
    rw [digit_eq]
    simp only [h, true_and, index_eq]
  · rename_i h
    simp [h]

theorem number_renewal (X : Family) (r : ℕ) :
    X.number 0 r = X.model.H r + 2 * ∑ i ∈ Finset.range (r+1), X.model.L i * V (r-i) := by
  rw [number_zero,root_renewal]

theorem classical_unified : uniform (fun X => X.number 0) := by
  rw [show (fun X => X.number 0) = rootCount from funext number_zero]
  exact roots_unified

end Seaweed.Family
