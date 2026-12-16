import IndexOne.LineRead
import IndexOne.LineEmbedSupport

/-!
# Linear coordinates on the seaweed and on the doubled Levi

In each matrix the trace recovers the final diagonal entry. All nonzero
off-diagonal entries occur in the signed interval list. This gives
injectivity, and the interval basis gives the dimension comparison.
-/
noncomputable section
namespace Seaweed.Standard.Line
open Family Module

variable (K : Type) [Field K] {r : ℕ} (p : Pair r)

private def readSeaLin : Sea K p →ₗ[K] H K r × (Signed p → K) where
  toFun := readSea K p
  map_add' x y := Prod.ext (readH_add K x.val y.val) rfl
  map_smul' c x := Prod.ext (readH_smul K c x.val) rfl

private def readAllLin : Both K p →ₗ[K] Coords K p where
  toFun := readAll K p
  map_add' x y := by
    refine Prod.ext (Prod.ext (readH_add K x.1.val y.1.val)
      (readH_add K x.2.val y.2.val)) (Prod.ext ?_ ?_) <;>
      funext i <;> cases i <;> rfl
  map_smul' c x := by
    refine Prod.ext (Prod.ext (readH_smul K c x.1.val)
      (readH_smul K c x.2.val)) (Prod.ext ?_ ?_) <;>
      funext i <;> cases i <;> rfl

variable [CharZero K]

private theorem readSea_zero (x : Sea K p) (hx : readSea K p x = 0) : x = 0 := by
  have hd : readH K x.val = 0 := congrArg Prod.fst hx
  have h (s : Signed p) : x.val (ends p s).1 (ends p s).2 = 0 :=
    congrFun (congrArg Prod.snd hx) s
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change V r at i j
  change x.val i j = 0
  rcases lt_trichotomy i j with hij|rfl|hji
  · by_contra hn
    exact hn (h (.inl ⟨(i,j),hij,(sea_support K p x hn).1⟩))
  · rw [← entry_readH K x.val (trace_sea_zero K p x) i,hd]
    simp [entry]
  · by_contra hn
    exact hn (h (.inr ⟨(j,i),hji,(sea_support K p x hn).2⟩))

private theorem readAll_zero (x : Both K p) (hx : readAll K p x = 0) : x = 0 := by
  have h₁ := congrArg Prod.fst hx
  have h₂ := congrArg Prod.snd hx
  have hd₁ := congrArg Prod.fst h₁
  have hd₂ := congrArg Prod.snd h₁
  have hu := congrArg Prod.fst h₂
  have hv := congrArg Prod.snd h₂
  apply Prod.ext
  · apply readSea_zero K (p.1,p.1) x.1
    refine Prod.ext hd₁ ?_
    funext i
    cases i with
    | inl e => exact congrFun hu (.inl e)
    | inr e => exact congrFun hv (.inl e)
  · apply readSea_zero K (p.2,p.2) x.2
    refine Prod.ext hd₂ ?_
    funext i
    cases i with
    | inl e => exact congrFun hv (.inr e)
    | inr e => exact congrFun hu (.inr e)

theorem sea_dim :
    finrank K (Sea K p) = r + Nat.card (Signed p) := by
  classical
  rw [Nat.card_eq_fintype_card,finrank_eq_card_basis (ordered K p (Equiv.refl _)),Fintype.card_sum,Fintype.card_fin]

private theorem sea_dim_eq :
    finrank K (Sea K p) = finrank K (H K r × (Signed p → K)) := by
  classical
  rw [sea_dim,Nat.card_eq_fintype_card,finrank_prod,Subspace.dual_finrank_eq,finrank_pi,finrank_pi,Fintype.card_fin]

private theorem both_dim_eq :
    finrank K (Both K p) = finrank K (Coords K p) := by
  classical
  change finrank K (Sea K (p.1,p.1) × Sea K (p.2,p.2)) = _
  rw [finrank_prod,sea_dim K (p.1,p.1),sea_dim K (p.2,p.2)]
  unfold Coords Transverse.Double
  simp only [Nat.card_eq_fintype_card,finrank_prod,Subspace.dual_finrank_eq,finrank_pi,Fintype.card_fin,Signed,
    Fintype.card_sum]
  omega

/-- Read the diagonal and each allowed signed interval of the seaweed. -/
def seaCoords : Sea K p ≃ₗ[K] H K r × (Signed p → K) :=
  let f := readSeaLin K p
  have hi : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (readSea_zero K p))
  LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (sea_dim_eq K p)).mp hi⟩

@[simp] theorem seaCoords_apply (x : Sea K p) : seaCoords K p x = readSea K p x := rfl

/-- Two Cartan coordinates and two complementary lists of root entries. -/
def coords : Both K p ≃ₗ[K] Coords K p :=
  let f := readAllLin K p
  have hi : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (readAll_zero K p))
  LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (both_dim_eq K p)).mp hi⟩

@[simp] theorem coords_apply (x : Both K p) : coords K p x = readAll K p x := rfl

end Seaweed.Standard.Line
end
