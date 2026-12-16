import IndexOne.BCDGenBracket

/-! # All interval and tail vectors are in the generated Lie algebra

Simple differences generate every uncut interval. At the B terminal
vertex one gets short roots, and a pair of short roots gives a sum.
At the C terminal vertex one gets twice a coordinate. A sum then gives
the other such coordinates by a second bracket. At the D fork the final
sum propagates to the left before its second endpoint moves.
-/
namespace Seaweed.Standard.Fold
open Family Matrix
variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}

include hx in
theorem diff_mem (p : Pair r) (i j : Fin r) (h : i < j) (ha : path p.1 i j) :
    vec K X (.diff i j) ∈ algebra K X r p := by
  have he : i.val+1 < r := by omega
  let u : Fin r := ⟨i.val+1,he⟩
  have hu : u.val = i.val+1 := rfl
  have hd : vec K X (.diff i u) = positive K X r i := by
    simp (disch := omega) [vec,positive,hx,hu,if_neg]
  have hm : vec K X (.diff i u) ∈ algebra K X r p :=
    hd.symm ▸ positive_mem K X r p i (ha i le_rfl h)
  by_cases eu : u = j
  · exact eu ▸ hm
  have h1 : u < j := by omega
  rw [← diff_diff K X hx i u j h.ne]
  exact (algebra K X r p).lie_mem hm (diff_mem p u j h1 (fun k hk => ha k (by omega)))
termination_by j.val - i.val
decreasing_by omega

theorem short_mem (p : Pair r) (i : Fin r) (ha : path p.1 i r) :
    vec K .B (.tip i) ∈ algebra K .B r p := by
  let u : Fin r := ⟨r-1,by have := i.isLt; omega⟩
  have hu : u.val = r-1 := rfl
  have hd : vec K .B (.tip u) = positive K .B r u := by
    have e : u.val + 1 = r := by omega
    have hm : mirror .B r r = r := by simp only [mirror,size]; omega
    simp only [positive,vec,e,hm,if_false,reduceCtorEq,false_and]
  have hm : vec K .B (.tip u) ∈ algebra K .B r p :=
    hd.symm ▸ positive_mem K .B r p u (ha u (by omega) u.isLt)
  by_cases eu : i = u
  · exact eu.symm ▸ hm
  rw [← diff_tip_B K i u]
  exact (algebra K .B r p).lie_mem
    (diff_mem K .B (by decide) p i u (by omega) (fun k hk _ => ha k hk k.isLt)) hm

variable [CharZero K]
theorem long_mem (p : Pair r) (i : Fin r) (ha : path p.1 i r) :
    vec K .C (.tip i) ∈ algebra K .C r p := by
  let u : Fin r := ⟨r-1,by have := i.isLt; omega⟩
  have hu : u.val = r-1 := rfl
  have hd : vec K .C (.tip u) = positive K .C r u := by
    have e : u.val + 1 = r := by omega
    simp [positive,vec,e]
  have hm : vec K .C (.tip u) ∈ algebra K .C r p :=
    hd.symm ▸ positive_mem K .C r p u (ha u (by omega) u.isLt)
  by_cases eu : i = u
  · exact eu.symm ▸ hm
  have h := diff_mem K .C (by decide) p i u (by omega) (fun k hk _ => ha k hk k.isLt)
  have hs := (algebra K .C r p).lie_mem h hm
  rw [diff_tip_C] at hs
  have tt := (algebra K .C r p).lie_mem h hs
  rw [diff_plus_C K i u eu] at tt
  have ht := (algebra K .C r p).smul_mem (2 : K)⁻¹ tt
  rwa [inv_smul_smul₀ two_ne_zero] at ht

omit [CharZero K] in
theorem fork_mem (p : Pair r) (i j : Fin r) (h : i < j)
    (ha : path p.1 i (r-2)) (hb : path p.1 (r-1) r)
    (hc : j.val+1 = r ∨ path p.1 (r-2) (r-1)) :
    vec K .D (.plus i j) ∈ algebra K .D r p := by
  let u : Fin r := ⟨r-2,by omega⟩
  let v : Fin r := ⟨r-1,by have := i.isLt; omega⟩
  have hu : u.val = r-2 := rfl
  have hv : v.val = r-1 := rfl
  have hd : vec K .D (.plus u v) = positive K .D r v := by
    have e : v.val + 1 = r := by omega
    simp [positive,vec,e,hu]
  have hm : vec K .D (.plus u v) ∈ algebra K .D r p :=
    hd.symm ▸ positive_mem K .D r p v (hb v (by omega) v.isLt)
  have hm' : vec K .D (.plus i v) ∈ algebra K .D r p := by
    by_cases he : i = u
    · exact he.symm ▸ hm
    rw [← diff_plus_left K .D (by decide) i u v (by omega)]
    exact (algebra K .D r p).lie_mem (diff_mem K .D (by decide) p i u (by omega) ha) hm
  by_cases he : j = v
  · exact he.symm ▸ hm'
  have hcut : path p.1 j v := by
    intro k hk hl
    by_cases hj : k.val < r-2
    · exact ha k (by omega) hj
    exact hc.resolve_left (by omega) k (by omega) (by omega)
  rw [← diff_plus_right K .D (by decide) i j v (by omega)]
  exact (algebra K .D r p).lie_mem (diff_mem K .D (by decide) p j v (by omega) hcut) hm'

include hx in
theorem of_on_mem (p : Pair r) (x : Tag r) (hv : Valid X x) (ha : On X p.1 x) :
    vec K X x ∈ algebra K X r p := by
  cases x with
  | diff i j => exact diff_mem K X hx p i j hv ha
  | tip i =>
    rcases hv with rfl|rfl
    · exact short_mem K p i ha
    · exact long_mem K p i ha
  | plus i j =>
    change i < j at hv
    cases X with
    | A => contradiction
    | B =>
      simp [On] at ha
      rw [← tip_tip_B]
      exact (algebra K .B r p).lie_mem
        (short_mem K p j (fun k hk => ha k (by omega))) (short_mem K p i ha)
    | C =>
      simp [On] at ha
      rw [← diff_tip_C]
      exact (algebra K .C r p).lie_mem
        (diff_mem K .C (by decide) p i j hv (fun k hk _ => ha k hk k.isLt))
        (long_mem K p j (fun k hk => ha k (by omega)))
    | D =>
      simp [On] at ha
      exact fork_mem K p i j hv ha.1 ha.2.1 ha.2.2

omit [CharZero K] in
theorem transpose_mem_swap (p : Pair r) (a : Mat K X r)
    (h : a ∈ algebra K X r p.swap) : aᵀ ∈ algebra K X r p := by
  unfold algebra at h
  induction h using LieSubalgebra.lieSpan_induction with
  | mem a ha =>
    rcases ha with ((⟨i,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)
    · have he : (diagonal K X r i)ᵀ = diagonal K X r i := by
        simp [Standard.diagonal,unit_transpose]
      rw [he]
      exact diagonal_mem K X r p i
    · exact negative_mem K X r p i hi
    · change ((positive K X r i)ᵀ)ᵀ ∈ _
      rw [transpose_transpose]
      exact positive_mem K X r p i hi
  | zero => rw [transpose_zero]; exact (algebra K X r p).zero_mem
  | add a b _ _ ha hb =>
    rw [transpose_add]
    exact (algebra K X r p).add_mem ha hb
  | smul t a _ ha =>
    rw [transpose_smul]
    exact (algebra K X r p).smul_mem _ ha
  | lie a b _ _ ha hb =>
    rw [Ring.lie_def,transpose_sub,transpose_mul,transpose_mul]
    exact (algebra K X r p).lie_mem hb ha


include hx

theorem vec_mem (_hr : X.startsAt ≤ r) (p : Pair r) (x : Pos X p.1) : vec K X x.val ∈ algebra K X r p :=
  of_on_mem K X hx p _ x.property.1 x.property.2

theorem neg_mem (_hr : X.startsAt ≤ r) (p : Pair r) (x : Pos X p.2) : (vec K X x.val)ᵀ ∈ algebra K X r p :=
  transpose_mem_swap K X p _ (of_on_mem K X hx p.swap _ x.property.1 x.property.2)

end Seaweed.Standard.Fold
