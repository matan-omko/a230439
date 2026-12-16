import IndexOne.BCDLayout

/-!
# Literal cascade roots as selected matrix labels

A mirrored pair in a completed block contributes exactly one signed
arc. Each successive pair in a B or D tail contributes two roots.
At odd tail length B keeps the final singleton, while D discards it.
Type C instead doubles all remaining coordinates.
-/
namespace Seaweed.Standard.Fold
open Family RootBits Seaweed.Classical
noncomputable section
variable {r : ℕ}

private theorem block_of_arc {i j : ℕ} (xs : List ℕ) (d : ℕ)
    (h : Arc xs d i j) : Block xs d i j := by
  induction xs generalizing d with
  | nil => exact h
  | cons n ns ih =>
    rw [Arc] at h
    rw [Block]
    rcases h with h|h
    · left; omega
    · exact .inr (ih _ h)

theorem center_mem (X : Family) (_hx : X ≠ .A) {r : ℕ} (_hr : X.startsAt ≤ r)
    (a : Row r) (t : Tag r) (hc : Center X a t) : InRow X a t := by
  rcases hc with h | h
  · obtain ⟨i,j,hij,harc,ht⟩ := h
    exact .inl ⟨i,j,hij,block_of_arc _ _ harc,ht⟩
  · right
    cases t with
    | tip i =>
      rw [tailMid] at h
      exact ⟨h.2.elim Or.inr (fun e => .inl e.1),h.1⟩
    | diff i j | plus i j =>
      rw [tailMid] at h
      exact ⟨Fin.lt_iff_val_lt_val.mpr (by omega),h.2.1⟩

private theorem rowAt_iff (xs : List ℕ) (s : Bool) (d : ℕ) (e : Cascade.Atom (Fin r)) :
    e ∈ Cascade.rowAt r d xs 0 s ↔
    ∃ i j : Fin r, i < j ∧ Arc xs d i.val j.val ∧ e = Cascade.edge s i j := by
  induction xs generalizing d with
  | nil =>
    rw [Cascade.rowAt]
    constructor
    · rintro ⟨i,h₁,h₂,_⟩; omega
    · rintro ⟨_,_,_,h,_⟩; exact h.elim
  | cons n ns ih =>
    rw [Cascade.rowAt,Set.mem_union,ih]
    constructor
    · rintro (⟨i,j,hl,hu,he,he'⟩|⟨i,j,h₁,h₂,h₃⟩)
      · exact ⟨i,j,Fin.lt_iff_val_lt_val.mpr (by omega),.inl ⟨hl,he⟩,he'⟩
      · exact ⟨i,j,h₁,.inr h₂,h₃⟩
    · rintro ⟨i,j,hij,h,he⟩
      rw [Fin.lt_iff_val_lt_val] at hij
      rw [Arc] at h
      rcases h with ⟨hl,hs⟩|h
      · exact .inl ⟨i,j,hl,by omega,hs,he⟩
      · exact .inr ⟨i,j,hij,h,he⟩

variable (K : Type) [Field K]
private theorem ordinary_form (X : Family) (s : Bool) (i j : Fin r) :
    root K X (ordinary s i j) = Cascade.Atom.form K (Cascade.edge s i j) := by
  unfold ordinary Cascade.edge
  split <;> simp [root,coord,i.isLt,j.isLt,Cascade.Atom.form]

private theorem completed (X : Family) (xs : List ℕ) (s : Bool) :
    Cascade.Atom.form K '' Cascade.incidence r xs 0 s =
    root K X '' {t : Tag r | basic (Arc xs 0) s t} := by
  ext f
  constructor
  · rintro ⟨e,he,rfl⟩
    obtain ⟨i,j,hij,harc,rfl⟩ := (rowAt_iff xs s 0 e).mp he
    exact ⟨_,⟨i,j,hij,harc,rfl⟩,ordinary_form K X s i j⟩
  · rintro ⟨_,⟨i,j,hij,harc,rfl⟩,rfl⟩
    exact ⟨_,(rowAt_iff xs s 0 _).mpr ⟨i,j,hij,harc,rfl⟩,(ordinary_form K X s i j).symm⟩

private theorem doubled_image (d : ℕ) (hd : d ≤ r) :
    doubled K r d (r-d) = root K .C '' {t : Tag r | tailMid .C d t} := by
  ext f
  constructor
  · rintro ⟨i,hi,h,rfl⟩
    exact ⟨.tip ⟨i,by omega⟩,⟨hi,.inl rfl⟩,by simp [root]⟩
  · rintro ⟨x,h,rfl⟩
    cases x with
    | diff i j | plus i j => exact (h.1 rfl).elim
    | tip i => exact ⟨i.val,h.1,by omega,by simp [root]⟩

private def pairLen (X : Family) (n : ℕ) := if X = .B then n else n - n%2

private theorem pair_step (X : Family) (n : ℕ) :
    pairLen X (n+2) = pairLen X n + 2 := by
  unfold pairLen
  split <;> omega

private theorem tail_decompose (X : Family) (hX : X = .B ∨ X = .D)
    (d : ℕ) (h : d+2 ≤ r) :
    {t : Tag r | tailMid X d t} =
      insert (.plus ⟨d,by omega⟩ ⟨d+1,by omega⟩)
        (insert (.diff ⟨d,by omega⟩ ⟨d+1,by omega⟩) {t : Tag r | tailMid X (d+2) t}) := by
  ext t
  rcases hX with rfl|rfl <;> cases t <;>
    simp [tailMid,Fin.ext_iff] <;> omega

private theorem paired_image_aux (X : Family) (hX : X = .B ∨ X = .D) (n d : ℕ)
    (hd : d+n = r) :
    paired K r d (pairLen X n) = root K X '' {t : Tag r | tailMid X d t} := by
  match n with
  | 0 =>
    have h : {t : Tag r | tailMid X d t} = ∅ := by
      ext t
      cases t <;> simp [tailMid] <;> omega
    rw [h,Set.image_empty]
    rcases hX with rfl|rfl <;> rfl
  | 1 =>
    rcases hX with rfl|rfl
    · have h : {t : Tag r | tailMid .B d t} = {.tip ⟨d,by omega⟩} := by
        ext t
        cases t <;> simp [tailMid,Fin.ext_iff] <;> omega
      rw [h,Set.image_singleton]
      rfl
    · have h : {t : Tag r | tailMid .D d t} = ∅ := by
        ext t
        cases t <;> simp [tailMid] <;> omega
      rw [h,Set.image_empty]
      rfl
  | n+2 =>
    rw [pair_step,paired,tail_decompose X hX d (by omega),Set.image_insert_eq,Set.image_insert_eq,
      paired_image_aux X hX n (d+2) (by omega)]
    rfl

private theorem literal_of_tail (X : Family) (a : Row r) (xs : List ℕ) (s : Bool)
    (tail : Set (H K r)) (hx : chunks X a = xs) (hs : twist X a = s)
    (ht : tail = root K X '' {t : Tag r | tailMid X xs.sum t}) :
    roots K r xs s tail = root K X '' {t : Tag r | Center X a t} := by
  have h : {t : Tag r | Center X a t} =
      {t : Tag r | basic (Arc xs 0) s t} ∪ {t : Tag r | tailMid X xs.sum t} := by
    simp only [Center,hx,hs]
    rfl
  rw [roots,h,Set.image_union,completed,ht]

theorem literal_eq (X : Family) (hx : X ≠ .A) {r : ℕ} (hr : X.startsAt ≤ r)
    (a : Row r) :
    CascadeLimit.literal K X r a = root K X '' {t : Tag r | Center X a t} := by
  have hu : (blocks (List.ofFn a)).sum ≤ r := by simpa using blocks_le (List.ofFn a)
  cases X with
  | A => contradiction
  | B =>
    apply literal_of_tail K .B a (blocks (List.ofFn a)) false _ rfl rfl
    exact paired_image_aux K .B (.inl rfl) (r - (blocks (List.ofFn a)).sum) _ (by omega)
  | C =>
    apply literal_of_tail K .C a (blocks (List.ofFn a)) false _ rfl rfl
    exact doubled_image K _ hu
  | D =>
    apply literal_of_tail K .D a (blocks (dCuts (List.ofFn a))) (dSign (List.ofFn a)) _ rfl rfl
    have hd := d_shape (u := List.ofFn a) (by simpa [startsAt] using hr)
    have hh : (List.ofFn a).length = r := by simp
    rw [hh] at hd
    exact paired_image_aux K .D (.inr rfl) (r - (blocks (dCuts (List.ofFn a))).sum) _ (by omega)

end
end Seaweed.Standard.Fold
