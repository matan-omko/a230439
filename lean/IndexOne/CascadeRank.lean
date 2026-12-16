import IndexOne.CascadeIncidence

/-!
# Independence of the signed incidence vectors of a single row

Insert each arc using the coordinate at its left endpoint as an explicit
witness of independence from earlier arcs and all later blocks. Pins are
handled the same way. The result also holds with a free suffix.
-/
namespace Seaweed.Cascade
open Module
noncomputable section
variable {r d n k p : ℕ} {xs : List ℕ} {s : Bool}
variable (K : Type) [Field K]

private def unitVec (i : ℕ) (j : Fin r) : K := if j.val = i then 1 else 0

private theorem rk_pins (h : d+p ≤ r) : rk K (pins r d p) = p := by
  induction p with
  | zero =>
    have hz : pins r d 0 = ∅ := by
      ext e
      simp [pins]; intro x hx hx'; omega
    simp [hz,rk,span]
  | succ p ih =>
    let a : Fin r := ⟨d+p,by omega⟩
    have he : pins r d (p+1) = insert (.pin a) (pins r d p) := by
      ext e
      constructor
      · rintro ⟨i,hd,hi,rfl⟩
        by_cases h₁ : i.val = d+p
        · exact Or.inl (congrArg Atom.pin (show i = a from Fin.ext h₁))
        · exact Or.inr ⟨i,hd,by omega,rfl⟩
      · rintro (rfl | ⟨i,hd,hi,rfl⟩)
        · exact ⟨a,by simp [a],by simp [a],rfl⟩
        · exact ⟨i,hd,by omega,rfl⟩
    have ht : Valid (pins r d p) (unitVec K (d+p)) := by
      rintro _ ⟨i,_,hi,rfl⟩
      simp [Atom.ok,unitVec,hi.ne]
    rw [he,rk_pin K ht (by simp [unitVec,a]),ih (by omega)]

private theorem edge_zero {w : Fin r → K} {a b : Fin r} (ha : w a = 0) (hb : w b = 0) :
    (edge s a b).ok w := by
  unfold edge
  split <;> simp [Atom.ok,ha,hb]

private theorem valid_after {i : ℕ} (h : i < d) : Valid (rowAt r d xs p s) (unitVec K i) := by
  induction xs generalizing d with
  | nil =>
    rw [rowAt]
    rintro _ ⟨j,hj,_,rfl⟩
    simp [Atom.ok,unitVec,show j.val ≠ i by omega]
  | cons n ns ih =>
    rw [rowAt, valid_union]
    refine ⟨?_,ih (by omega)⟩
    rintro _ ⟨a,b,ha,ha',e,rfl⟩
    apply edge_zero
    · simp [unitVec,show a.val ≠ i by omega]
    · simp [unitVec,show b.val ≠ i by omega]

private theorem rk_arcs (hr : d+n ≤ r) (hk : k ≤ n/2) :
    rk K (arcs r d n k s ∪ rowAt r (d+n) xs p s) =
      rk K (rowAt r (d+n) xs p s) + k := by
  induction k with
  | zero =>
    have hz : arcs r d n 0 s = ∅ := by
      ext e
      simp [arcs]; intro x hx hx'; omega
    simp [hz]
  | succ k ih =>
    let a : Fin r := ⟨d+k,by omega⟩
    let b : Fin r := ⟨d+n-1-k,by omega⟩
    have ha : a.val = d+k := rfl
    have hb : b.val = d+n-1-k := rfl
    have he : arcs r d n (k+1) s = insert (edge s a b) (arcs r d n k s) := by
      ext e
      constructor
      · rintro ⟨u,v,hu,hu',e,rfl⟩
        by_cases hh : u.val = d+k
        · exact Or.inl (congrArg₂ (edge s) (show u = a from Fin.ext hh)
            (show v = b from Fin.ext (by omega)))
        · exact Or.inr ⟨u,v,hu,by omega,e,rfl⟩
      · rintro (rfl | ⟨u,v,hu,hu',e,rfl⟩)
        · exact ⟨a,b,by omega,by omega,by omega,rfl⟩
        · exact ⟨u,v,hu,by omega,e,rfl⟩
    have ht : Valid (arcs r d n k s ∪ rowAt r (d+n) xs p s) (unitVec K (d+k)) := by
      rw [valid_union]
      refine ⟨?_,valid_after K (by omega)⟩
      rintro _ ⟨u,v,hu,hu',e,rfl⟩
      apply edge_zero
      · simp [unitVec,hu'.ne]
      · simp [unitVec,show v.val ≠ d+k by omega]
    have hn : ¬(edge s a b).ok (unitVec K (d+k)) := by
      unfold edge
      split <;> simp [Atom.ok,unitVec,ha,show b.val ≠ d+k by omega]
    rw [he,Set.insert_union,rk_insert K ht hn,ih (by omega),Nat.add_assoc]

theorem rowAt_rk (h : d + xs.sum + p ≤ r) :
    rk K (rowAt r d xs p s) = Cert.edges xs + p := by
  induction xs generalizing d with
  | nil =>
    simp only [List.sum_nil,Nat.add_zero] at h
    simpa [rowAt,Cert.edges] using rk_pins K h
  | cons n ns ih =>
    rw [List.sum_cons] at h
    rw [rowAt,rk_arcs K (by omega) le_rfl,ih (by omega)]
    simp only [Cert.edges,List.map_cons,List.sum_cons]
    omega

theorem incidence_rk (s : Bool) (h : xs.sum+p ≤ r) :
    rk K (incidence r xs p s) = Cert.edges xs+p := by
  exact rowAt_rk K (d := 0) (by simpa using h)

end
end Seaweed.Cascade
