import IndexOne.BCDClip

/-!
# Embedding the seaweed in its doubled Levi

Each projection retains matrix entries of equal level for one row.
Together the projections retain all the diagonal entries, the positive
root coordinates from the first row, and the negative ones from the
second. Thus they jointly detect every element.
-/

noncomputable section
namespace Seaweed.Standard.Fold
open Family Matrix

variable (K : Type) [Field K] [CharZero K] (X : Family) (hx : X ≠ .A) {r : ℕ}
    (hr : X.startsAt ≤ r) (p : Pair r)
include hx hr

def embed : Sea K X p →ₗ⁅K⁆ Both K X p where
  toFun x := (⟨_,clip_mem K X hx hr p p.1 x⟩,⟨_,clip_mem K X hx hr p p.2 x⟩)
  map_add' x y := Prod.ext (Subtype.ext ((clipLinear K X p.1).map_add x.val y.val))
    (Subtype.ext ((clipLinear K X p.2).map_add x.val y.val))
  map_smul' c x := Prod.ext (Subtype.ext ((clipLinear K X p.1).map_smul c x.val))
    (Subtype.ext ((clipLinear K X p.2).map_smul c x.val))
  map_lie' {x y} := Prod.ext (Subtype.ext (clip_lie K X hx hr p (.inl rfl) x y))
    (Subtype.ext (clip_lie K X hx hr p (.inr rfl) x y))

@[simp] theorem embed_fst (x : Sea K X p) :
    (embed K X hx hr p x).1.val = clip K X p.1 x.val := rfl

@[simp] theorem embed_snd (x : Sea K X p) :
    (embed K X hx hr p x).2.val = clip K X p.2 x.val := rfl

theorem embed_injective : Function.Injective (embed K X hx hr p) := by
  classical
  intro x y he
  have e₁ : clip K X p.1 x.val = clip K X p.1 y.val :=
    congrArg (fun z : Both K X p => z.1.val) he
  have e₂ : clip K X p.2 x.val = clip K X p.2 y.val :=
    congrArg (fun z : Both K X p => z.2.val) he
  have h (z : Sea K X p) :
      z.val ∈ Submodule.span K (Set.range (basisVec K X p)) := by
    rw [span_eq K X hx hr p]
    exact z.property
  apply Subtype.ext
  rw [← expand K X hx hr p _ (h x),← expand K X hx hr p _ (h y)]
  refine Finset.sum_congr rfl (fun i _ => congrArg (· • basisVec K X p i) ?_)
  rcases i with i|t|t
  · change get K X x.val i i = get K X y.val i i
    simp only [get,dif_pos (fit X hx i)]
    exact (clip_eq K X p.1 _ rfl).symm.trans (by rw [e₁,clip_eq K X p.1 _ rfl])
  · have eq := congrArg (fun m => read K X m t.val) e₁
    dsimp only at eq
    rw [read_clip K X hx hr _ _ _ t.property.1,read_clip K X hx hr _ _ _ t.property.1,
      if_pos t.property.2,if_pos t.property.2] at eq
    exact eq
  · have eq := congrArg (fun m => read K X mᵀ t.val) e₂
    dsimp only at eq
    rw [← clip_transpose,← clip_transpose,
      read_clip K X hx hr _ _ _ t.property.1,read_clip K X hx hr _ _ _ t.property.1,
      if_pos t.property.2,if_pos t.property.2] at eq
    exact eq

end Seaweed.Standard.Fold
