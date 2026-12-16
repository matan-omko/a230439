import IndexOne.BCDEmbed
import IndexOne.BCDRead

/-! # The image of the matrix seaweed under its two Levi projections -/
noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix LinearMap Transverse
variable (K : Type) [Field K] (X : Family) (hx : X ≠ .A) {r : ℕ}
    (hr : X.startsAt ≤ r) (p : Pair r)

/-- Exchange the positive and negative copies on common roots and vanish elsewhere. -/
def copy : (Signed X p → K) →ₗ[K] (Signed X p → K) := by
  classical
  exact {
    toFun := fun v => Sum.elim
      (fun i => if h : On X p.2 i.val then v (.inr ⟨i.val,i.property.1,h⟩) else 0)
      (fun i => if h : On X p.1 i.val then v (.inl ⟨i.val,i.property.1,h⟩) else 0)
    map_add' := by
      intro u v
      funext i
      rcases i with i|i <;> simp only [Sum.elim_inl,Sum.elim_inr,Pi.add_apply] <;> split <;> simp
    map_smul' := by
      intro c u
      funext i
      rcases i with i|i <;> simp only [Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,
        RingHom.id_apply] <;> split <;> simp }

include hx hr

theorem read_on (x : Sea K X p) (t : Tag r) (ht : Valid X t) :
    (read K X x.val t ≠ 0 → On X p.1 t) ∧ (read K X x.valᵀ t ≠ 0 → On X p.2 t) := by
  have h := pivot_lt X hx t ht
  simp only [read,get,dif_pos (h.1.trans h.2),dif_pos h.2,Matrix.transpose_apply]
  constructor
  · intro hn
    have hp := pivot_level X hx hr p.1 t ht
    exact hp.2.mp (le_antisymm (support K X hx hr p x hn).1 hp.1)
  · intro hn
    have hp := pivot_level X hx hr p.2 t ht
    exact hp.2.mp (le_antisymm (support K X hx hr p x hn).2 hp.1)

variable [CharZero K]

theorem image_coords (x : Sea K X p) :
    coords K X hx hr p (embed K X hx hr p x) =
      (((seaCoords K X hx hr p x).1,(seaCoords K X hx hr p x).1),
        (seaCoords K X hx hr p x).2,copy K X p (seaCoords K X hx hr p x).2) := by
  classical
  rw [coords_apply,seaCoords_apply,readAll,embed_fst,embed_snd,readH_clip,readH_clip]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    rcases i with i|i
    · simp only [Sum.elim_inl,read_clip K X hx hr _ _ _ i.property.1,if_pos i.property.2]
      rfl
    · simp only [Sum.elim_inr,← clip_transpose,read_clip K X hx hr _ _ _ i.property.1,
        if_pos i.property.2]
      rfl
  · funext i
    rcases i with i|i
    · simp only [copy,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inl,← clip_transpose,
        read_clip K X hx hr _ _ _ i.property.1,if_pos i.property.2]
      split
      · rfl
      · rename_i h
        exact _root_.Classical.byContradiction fun hn => h ((read_on K X hx hr p x _ i.property.1).2 hn)
    · simp only [copy,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inr,
        read_clip K X hx hr _ _ _ i.property.1,if_pos i.property.2]
      split
      · rfl
      · rename_i h
        exact _root_.Classical.byContradiction fun hn => h ((read_on K X hx hr p x _ i.property.1).1 hn)

theorem graph_eq :
    (range (embed K X hx hr p).toLinearMap).map (coords K X hx hr p).toLinearMap =
      q (H K r) (copy K X p) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    change coords K X hx hr p (embed K X hx hr p x) ∈ _
    rw [image_coords]
    exact ⟨rfl,rfl⟩
  · rcases z with ⟨⟨u,v⟩,x,y⟩
    rintro ⟨(h : u = v),(g : copy K X p x = y)⟩
    subst v y
    obtain ⟨w,hw⟩ := (seaCoords K X hx hr p).surjective (u,x)
    refine ⟨_,⟨w,rfl⟩,?_⟩
    change coords K X hx hr p (embed K X hx hr p w) = _
    rw [image_coords,hw]

end Seaweed.Standard.Fold
