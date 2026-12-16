import IndexOne.LineEmbed
import IndexOne.LineCoords

/-! # The image of a seaweed under the two Levi projections -/
noncomputable section
namespace Seaweed.Standard.Line
open Family LinearMap Transverse
variable (K : Type) [Field K] [CharZero K] {r : ℕ} (p : Pair r)

/-- Keep both copies of a coordinate exactly on the common intervals. -/
def copy : (Signed p → K) →ₗ[K] (Signed p → K) := by
  classical
  exact {
    toFun := fun v => Sum.elim
      (fun i => if h : Link p.2 i.val.1 i.val.2 then v (.inr ⟨i.val,i.property.1,h⟩) else 0)
      (fun i => if h : Link p.1 i.val.1 i.val.2 then v (.inl ⟨i.val,i.property.1,h⟩) else 0)
    map_add' := by
      intro u v
      funext i
      rcases i with i|i <;> simp only [Sum.elim_inl,Sum.elim_inr,Pi.add_apply] <;> split <;> simp
    map_smul' := by
      intro c u
      funext i
      rcases i with i|i <;> simp only [Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,
        RingHom.id_apply] <;> split <;> simp }

omit [CharZero K] in
theorem readH_clip (a : Row r) (m : Mat K .A r) :
    readH K (clip K a m) = readH K m := by
  simp only [readH,clip_eq K a m (linked.refl a _)]

theorem image_coords (x : Sea K p) :
    coords K p (embed K p x) =
      (((seaCoords K p x).1,(seaCoords K p x).1),
        (seaCoords K p x).2,copy K p (seaCoords K p x).2) := by
  rw [coords_apply,seaCoords_apply,readAll,embed_fst,embed_snd,readH_clip,readH_clip]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    rcases i with i|i
    · exact clip_eq K p.1 x.val ⟨i.property.2,Link.backward i.property.1.le⟩
    · exact clip_eq K p.2 x.val ⟨Link.backward i.property.1.le,i.property.2⟩
  · funext i
    rcases i with i|i
    · simp only [copy,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inl]
      rw [clip_eq K p.1 x.val ⟨Link.backward i.property.1.le,i.property.2⟩]
      split
      · rfl
      · rename_i h
        exact _root_.Classical.byContradiction fun hn => h (sea_support K p x hn).2
    · simp only [copy,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inr]
      rw [clip_eq K p.2 x.val ⟨i.property.2,Link.backward i.property.1.le⟩]
      split
      · rfl
      · rename_i h
        exact _root_.Classical.byContradiction fun hn => h (sea_support K p x hn).1

theorem graph_eq :
    (range (embed K p).toLinearMap).map (coords K p).toLinearMap = q (H K r) (copy K p) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    change coords K p (embed K p x) ∈ _
    rw [image_coords]
    exact ⟨rfl,rfl⟩
  · rcases z with ⟨⟨u,v⟩,x,y⟩
    rintro ⟨(h : u = v),(g : copy K p x = y)⟩
    subst v y
    obtain ⟨w,hw⟩ := (seaCoords K p).surjective (u,x)
    refine ⟨_,⟨w,rfl⟩,?_⟩
    change coords K p (embed K p w) = _
    rw [image_coords,hw]

end Seaweed.Standard.Line
