import IndexOne.BCDDoubleBase
import IndexOne.BCDBasis

/-! # Coordinates on the matrix seaweed and its doubled Levi -/
noncomputable section
namespace Seaweed.Standard.Fold
open Family Module Seaweed.Classical Matrix

variable (K : Type) [Field K] (X : Family) {r : ℕ} (p : Pair r)

theorem readH_basis (m : Mat K X r) (i : Fin r) :
    readH K X m (Pi.basisFun K (Fin r) i) = get K X m i i := by
  have he (j : Fin r) : coord K r j.val (Pi.basisFun K (Fin r) i) =
      if j = i then 1 else 0 := by
    simp [coord,j.isLt,Cascade.Atom.form,Pi.basisFun_apply,Pi.single_apply]
  have hi : i.val < size X r := by cases X <;> simp [size] <;> omega
  simp only [readH,LinearMap.sum_apply,LinearMap.smul_apply,he]
  simp [get,hi]

theorem readH_add (m n : Mat K X r) : readH K X (m+n) = readH K X m + readH K X n := by
  simp only [readH,Matrix.add_apply,add_smul,Finset.sum_add_distrib]

theorem readH_smul (c : K) (m : Mat K X r) : readH K X (c • m) = c • readH K X m := by
  simp only [readH,Matrix.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

private theorem read_add (m n : Mat K X r) (t : Tag r) :
    read K X (m+n) t = read K X m t + read K X n t :=
  map_add (readAt K X t) m n

private theorem read_smul (c : K) (m : Mat K X r) (t : Tag r) :
    read K X (c • m) t = c • read K X m t :=
  map_smul (readAt K X t) c m

private def readSeaLin : Sea K X p →ₗ[K] H K r × (Signed X p → K) where
  toFun := readSea K X p
  map_add' x y := by
    refine Prod.ext (readH_add K X x.val y.val) ?_
    funext i
    rcases i with i|i
    · exact read_add K X x.val y.val i.val
    · exact read_add K X x.valᵀ y.valᵀ i.val
  map_smul' c x := by
    refine Prod.ext (readH_smul K X c x.val) ?_
    funext i
    rcases i with i|i
    · exact read_smul K X c x.val i.val
    · exact read_smul K X c x.valᵀ i.val

private def readAllLin : Both K X p →ₗ[K] Coords K X p where
  toFun := readAll K X p
  map_add' x y := by
    refine Prod.ext (Prod.ext (readH_add K X x.1.val y.1.val)
      (readH_add K X x.2.val y.2.val)) (Prod.ext ?_ ?_) <;>
      funext i <;> rcases i with i|i
    · exact read_add K X x.1.val y.1.val i.val
    · exact read_add K X x.2.valᵀ y.2.valᵀ i.val
    · exact read_add K X x.1.valᵀ y.1.valᵀ i.val
    · exact read_add K X x.2.val y.2.val i.val
  map_smul' c x := by
    refine Prod.ext (Prod.ext (readH_smul K X c x.1.val)
      (readH_smul K X c x.2.val)) (Prod.ext ?_ ?_) <;>
      funext i <;> rcases i with i|i
    · exact read_smul K X c x.1.val i.val
    · exact read_smul K X c x.2.valᵀ i.val
    · exact read_smul K X c x.1.valᵀ i.val
    · exact read_smul K X c x.2.val i.val

section
variable [CharZero K] (hx : X ≠ .A) (hr : X.startsAt ≤ r)
include hx hr

private theorem readSea_zero (x : Sea K X p) (h : readSea K X p x = 0) : x = 0 := by
  classical
  have hd : readH K X x.val = 0 := congrArg Prod.fst h
  have h₁ := congrArg Prod.snd h
  have he (i : Fin r ⊕ Signed X p) : evalAt K X p i x.val = 0 := by
    rcases i with i|i|i
    · change get K X x.val i i = 0
      rw [← readH_basis,hd,LinearMap.zero_apply]
    · exact congrFun h₁ (.inl i)
    · exact congrFun h₁ (.inr i)
  have hs : x.val ∈ Submodule.span K (Set.range (basisVec K X p)) := by
    rw [span_eq K X hx hr]
    exact x.property
  apply Subtype.ext
  change x.val = 0
  rw [← expand K X hx hr p x.val hs]
  simp [he]

private theorem readAll_zero (x : Both K X p) (h : readAll K X p x = 0) : x = 0 := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have hd₁ := congrArg Prod.fst h₁
  have hd₂ := congrArg Prod.snd h₁
  have hu := congrArg Prod.fst h₂
  have hv := congrArg Prod.snd h₂
  apply Prod.ext
  · apply readSea_zero K X (p.1,p.1) hx hr x.1
    refine Prod.ext hd₁ ?_
    funext i
    cases i with
    | inl e => exact congrFun hu (.inl e)
    | inr e => exact congrFun hv (.inl e)
  · apply readSea_zero K X (p.2,p.2) hx hr x.2
    refine Prod.ext hd₂ ?_
    funext i
    cases i with
    | inl e => exact congrFun hv (.inr e)
    | inr e => exact congrFun hu (.inr e)

private theorem sea_dim_eq :
    finrank K (Sea K X p) = finrank K (H K r × (Signed X p → K)) := by
  classical
  rw [sea_dim K X hx hr p,Nat.card_eq_fintype_card,finrank_prod,Subspace.dual_finrank_eq,
      finrank_pi,finrank_pi,Fintype.card_fin]

private theorem both_dim_eq :
    finrank K (Both K X p) = finrank K (Coords K X p) := by
  classical
  change finrank K (Sea K X (p.1,p.1) × Sea K X (p.2,p.2)) = _
  rw [finrank_prod,sea_dim K X hx hr (p.1,p.1),sea_dim K X hx hr (p.2,p.2)]
  unfold Coords Transverse.Double
  simp only [Nat.card_eq_fintype_card,finrank_prod,Subspace.dual_finrank_eq,finrank_pi,
    Fintype.card_fin,Signed,Fintype.card_sum]
  omega

end

variable [CharZero K]

def seaCoords (hx : X ≠ .A) (hr : X.startsAt ≤ r) (p : Pair r) :
    Sea K X p ≃ₗ[K] H K r × (Signed X p → K) :=
  let f := readSeaLin K X p
  have hi : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (readSea_zero K X p hx hr))
  LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (sea_dim_eq K X p hx hr)).mp hi⟩

@[simp] theorem seaCoords_apply (hx : X ≠ .A) (hr : X.startsAt ≤ r) (p : Pair r)
    (x : Sea K X p) : seaCoords K X hx hr p x = readSea K X p x := rfl

def coords (hx : X ≠ .A) (hr : X.startsAt ≤ r) (p : Pair r) :
    Both K X p ≃ₗ[K] Coords K X p :=
  let f := readAllLin K X p
  have hi : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (readAll_zero K X p hx hr))
  LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (both_dim_eq K X p hx hr)).mp hi⟩

@[simp] theorem coords_apply (hx : X ≠ .A) (hr : X.startsAt ≤ r) (p : Pair r)
    (x : Both K X p) : coords K X hx hr p x = readAll K X p x := rfl

end Seaweed.Standard.Fold
