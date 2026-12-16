import IndexOne.BCDLayerBase

/-! # Orthogonality and layer order in the classical tail -/
namespace Seaweed.Standard.Fold
open Family
set_option maxHeartbeats 2200000
variable {r : ℕ}

theorem tail_orth (X : Family) (_hx : X ≠ .A) {r : ℕ} (d : ℕ) :
    Orthogonal X (tailMid (r:=r) X d) := by
  intro t c ht hc hn
  by_cases hc0 : X = .C <;> cases t <;> cases c <;>
    simp [hc0,tailMid,Tag.diff.injEq,Tag.plus.injEq,Tag.tip.injEq,reduceCtorEq,
      Fin.ext_iff] at ht hc hn <;>
    simp [hc0,hit,evalZ,valAt,Fin.ext_iff] <;> (try split_ifs) <;> omega

theorem tail_before (X : Family) (d : ℕ) (c t : Tag r) (hc : tailMid X d c)
    (hc' : lvl c = 2 * start c) (ht : Valid X t) (hle : start c ≤ start t) :
    Before X (tailMid X d) c t := by
  intro b hb hb' hn
  have hzero (k : Fin r) (hk : start c ≤ k.val) : valAt X b k = 0 := by
    by_cases hc0 : X = .C <;> cases c <;> cases b <;>
      simp [hc0,tailMid,start,lvl,Tag.diff.injEq,Tag.plus.injEq,Tag.tip.injEq,reduceCtorEq,
        Fin.ext_iff] at hc hc' hb hb' hn hk <;>
      simp [hc0,valAt,Fin.ext_iff] <;> (try split_ifs) <;> omega
  cases t with
  | diff i j =>
    change i < j at ht
    change start c ≤ i.val at hle
    rw [hit,evalZ,hzero i hle,hzero j (by omega),sub_zero]
  | plus i j =>
    change i < j at ht
    change start c ≤ i.val at hle
    rw [hit,evalZ,hzero i hle,hzero j (by omega),add_zero]
  | tip i =>
    change start c ≤ i.val at hle
    rw [hit,evalZ,hzero i hle]
    simp

end Seaweed.Standard.Fold
