import IndexOne.BCDCoroot
import IndexOne.BCDLiteral
import IndexOne.BCDPath
import IndexOne.BCDPositive

/-!
# A grading element in the actual cascade span

Give every signed root its first nonorthogonal cascade root. All previous
coroots annihilate it. Choosing the integer coefficients in the opposite
order therefore gives a grading with strictly positive integral weights.
-/
noncomputable section
namespace Seaweed.Standard.Fold
open Family Seaweed.Classical
variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}
    (hr : X.startsAt ≤ r) (a : Row r)
    (pcs : Pieces K X (InRow X a) (Center X a)) (ort : Orthogonal X (Center X a))

private abbrev Mark (X : Family) (a : Row r) := {t : Tag r // Center X a t}

include hx hr pcs ort in
private theorem first_hit (t : Pos X a) :
    ∃ c : Mark X a, 0 < hit X t.val c.val ∧ Before X (Center X a) c.val t.val := by
  by_cases h : Center X a t.val
  · refine ⟨⟨t.val,h⟩,?_, fun b hb _ hne => ort t.val b h hb (Ne.symm hne)⟩
    exact (hit_self X t.val t.property.1).symm ▸ (by decide : (0 : ℤ) < 2)
  · obtain ⟨_,c,_,_,hc,ht,_,hb,_⟩ :=
      pcs _ ((inRow_iff X hx hr a _).mpr t.property) h
    exact ⟨⟨c,hc⟩,ht.symm ▸ (by decide : (0 : ℤ) < 1), hb⟩

include hx hr pcs ort in
private theorem positive_coeff [Fintype (Mark X a)] :
    ∃ w : Mark X a → ℤ, ∀ t : Pos X a, 0 < ∑ m, w m * hit X t.val m.val := by
  classical
  choose own ho hb using first_hit K X hx hr a pcs ort
  exact positive_sum (fun m t => hit X t.val m.val) (fun c => lvl c.val) own ho
    (fun c t hl hn => hb t c.val c.property hl (fun e => hn (Subtype.ext e)))


private def asVector (r : ℕ) : H K r →ₗ[K] (Fin r → K) where
  toFun := readVec K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [CharZero K]
include hx hr pcs ort in
theorem exists_grading :
    ∃ g : H K r, g ∈ X.spans K r a ∧ ∀ t : Pos X a, ∃ n : ℕ,
      0 < n ∧ root K X t.val (readVec K g) = (n : K) := by
  classical
  obtain ⟨w,hw⟩ := positive_coeff K X hx hr a pcs ort
  let v (m : Mark X a) := corH K X m.val
  have hm (m : Mark X a) : v m ∈ X.spans K r a := by
    rw [← CascadeLimit.literal_span K X r a,literal_eq K X hx hr a]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,m.property,rfl⟩)
  refine ⟨∑ m, (w m : K) • v m,
    Submodule.sum_mem _ (fun m _ => Submodule.smul_mem _ _ (hm m)),?_⟩
  intro t
  let n := ∑ m, w m * hit X t.val m.val
  have hn : 0 < n := hw t
  refine ⟨n.toNat,by omega,?_⟩
  have hv (m : Mark X a) : asVector K r (v m) = cor K X m.val :=
    readVec_corH K X m.val ((inRow_iff X hx hr a m.val).mp
      (center_mem X hx hr a m.val m.property)).1
  change root K X t.val (asVector K r _) = _
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hn.le]
  simp only [n,map_sum,map_smul,smul_eq_mul,hv,root_cor,Int.cast_sum,Int.cast_mul]

structure Grading (X : Family) (a : Row r) where
  value : H K r
  mem : value ∈ X.spans K r a
  width : Pos X a → ℕ
  pos : ∀ i, 0 < width i
  eval : ∀ i, root K X i.val (readVec K value) = (width i : K)

def grading (hx : X ≠ .A) (hr : X.startsAt ≤ r)
    (pcs : Pieces K X (InRow X a) (Center X a)) (ort : Orthogonal X (Center X a)) :
    Grading K X a := by
  let h := exists_grading K X hx hr a pcs ort
  let e := h.choose_spec.2
  exact ⟨h.choose,h.choose_spec.1,fun i => (e i).choose,
    fun i => (e i).choose_spec.1,fun i => (e i).choose_spec.2⟩

end Seaweed.Standard.Fold
