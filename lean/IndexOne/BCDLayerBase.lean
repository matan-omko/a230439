import IndexOne.BCDLayout

/-! # Coroot values and the order of removal of positive roots -/
noncomputable section
namespace Seaweed.Standard.Fold
open Family Seaweed.Classical
variable {r : ℕ}

def lvl : Tag r → ℕ
  | .diff i _ => 2*i.val+1
  | .plus i _ | .tip i => 2*i.val

def valAt (X : Family) (t : Tag r) (k : Fin r) : ℤ :=
  match t with
  | .diff i j => (if k = i then 1 else 0) - (if k = j then 1 else 0)
  | .plus i j => (if k = i then 1 else 0) + (if k = j then 1 else 0)
  | .tip i => if k = i then (if X = .C then 1 else 2) else 0

def evalZ (X : Family) (t : Tag r) (h : Fin r → ℤ) : ℤ :=
  match t with
  | .diff i j => h i - h j
  | .plus i j => h i + h j
  | .tip i => if X = .C then 2 * h i else h i

def hit (X : Family) (t c : Tag r) := evalZ X t (valAt X c)

def Before (X : Family) (M : Tag r → Prop) (c t : Tag r) : Prop :=
  ∀ b : Tag r, M b → lvl b ≤ lvl c → b ≠ c → hit X t b = 0

def Good (K : Type) [Field K] (X : Family) (M : Tag r → Prop) (t u c : Tag r) : Prop :=
  M c ∧ hit X t c = 1 ∧ hit X u c = 1 ∧
  Before X M c t ∧ Before X M c u ∧
  root K X t + root K X u = root K X c ∧ ⁅vec K X t,vec K X u⁆ ≠ 0

theorem Good.symm {K : Type} [Field K] {X : Family} {M : Tag r → Prop} {t u c : Tag r}
    (h : Good K X M t u c) : Good K X M u t c := by
  obtain ⟨a,b,d,e,f,g,j⟩ := h
  exact ⟨a,d,b,f,e,(add_comm _ _).trans g,fun hz => j (by rw [← lie_skew,hz,neg_zero])⟩

def Pieces (K : Type) [Field K] (X : Family) (A M : Tag r → Prop) : Prop :=
  ∀ t, A t → ¬M t → ∃ u c, A u ∧ ¬M u ∧ Good K X M t u c

def Orthogonal (X : Family) (M : Tag r → Prop) : Prop :=
  ∀ t c, M t → M c → t ≠ c → hit X t c = 0

variable (K : Type) [Field K] (X : Family)
def cor (t : Tag r) : Fin r → K := fun i => (valAt X t i : K)
def readVec (u : H K r) : Fin r → K := fun i => u (Pi.basisFun K (Fin r) i)

theorem coord_apply (i : Fin r) (u : Fin r → K) : coord K r i.val u = u i := by
  rw [coord,dif_pos i.isLt]
  rfl

theorem root_int (t : Tag r) (u : Fin r → ℤ) :
    root K X t (fun i => (u i : K)) = (evalZ X t u : K) := by
  cases t <;> simp [root,evalZ,coord_apply,apply_ite (fun f : H K r => f _),
    apply_ite (Int.cast : ℤ → K),smul_eq_mul]
  split <;> simp [coord_apply]

theorem root_cor (t c : Tag r) :
    root K X t (cor K X c) = (hit X t c : K) := root_int K X t _

theorem hit_self (t : Tag r) (ht : Valid X t) : hit X t t = 2 := by
  cases t with
  | diff i j | plus i j =>
    have hn := (show i < j from ht).ne
    simp [hit,evalZ,valAt,hn,Ne.symm hn]
  | tip i => simp [hit,evalZ,valAt]; split <;> decide

end Seaweed.Standard.Fold
