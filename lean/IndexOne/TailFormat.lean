import IndexOne.TypeD

/-!
# Recovering the final cut letters from the residual list

When all remaining cuts lie in one row, the row's part lengths determine
the remaining word. In type D, a final block of length 2 or 3 can be
represented as singletons and one or two erased cuts just before the end.
-/
namespace Seaweed.Cert
open TypeC (parts)
open TypeD (tailOK restore)

private def rowWord (b : Bool) (xs : List ℕ) : Word :=
  xs.flatMap fun x => List.replicate (x-1) none ++ [some b]

private theorem row_append (b : Bool) (p q : List ℕ) :
    rowWord b (p ++ q) = rowWord b p ++ rowWord b q := by
  simp [rowWord]

private theorem recover {w : Word} {b : Bool}
    (hm : ∀ c : Bool, some c ∈ w → c = b) (d : ℕ)
    (he : (w = [] ∧ d = 0) ∨ Ends b w) :
    rowWord b (parts b d w) = List.replicate d none ++ w := by
  induction w generalizing d with
  | nil =>
    have hd : d = 0 := by simpa [Ends] using he
    simp [hd, rowWord, parts]
  | cons a w ih =>
    have hend : Ends b (a :: w) := by simpa using he
    have hs (c : Bool) (h : some c ∈ w) : c = b := hm c (List.mem_cons_of_mem _ h)
    have ht : w ≠ [] → Ends b w := by
      cases w with
      | nil => simp
      | cons a' w' => simpa [Ends] using hend
    cases a with
    | none =>
      have hn : w ≠ [] := by rintro rfl; simp [Ends] at hend
      rw [parts, if_neg (by simp), ih hs (d+1) (.inr (ht hn))]
      rw [List.replicate_succ',List.append_assoc]
      rfl
    | some c =>
      obtain rfl := hm c (by simp)
      have ha := ih hs 0 (by by_cases hn : w = []; exact .inl ⟨hn,rfl⟩; exact .inr (ht hn))
      simp only [List.replicate_zero,List.nil_append] at ha
      rw [parts, if_pos rfl]
      change (List.replicate d none ++ [some c]) ++ rowWord c (parts c 0 w) = _
      rw [ha,List.append_assoc]
      rfl

private theorem recover_zero {w : Word} {b : Bool}
    (hm : ∀ c : Bool, some c ∈ w → c = b) (he : w = [] ∨ Ends b w) :
    rowWord b (parts b 0 w) = w := by
  simpa using recover hm 0 (he.imp_left fun e => ⟨e,rfl⟩)

private theorem row_ones (b : Bool) {xs : List ℕ} (h : ∀ x ∈ xs, x = 1) :
    rowWord b xs = List.replicate xs.length (some b) := by
  have he := List.eq_replicate_iff.mpr (show xs.length = xs.length ∧ ∀ x ∈ xs, x = 1 from ⟨rfl,h⟩)
  conv => lhs; rw [he]
  generalize xs.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    exact congrArg (List.cons (some b)) ih

theorem c_format {more : Word} {b : Bool}
    (hm : ∀ c : Bool, some c ∈ more → c = b) (he : more = [] ∨ Ends b more)
    (ht : ∀ x ∈ parts b 0 more, x = 1) :
    more = List.replicate more.length (some b) := by
  have hr := (recover_zero hm he).symm.trans (row_ones b ht)
  have hl := congrArg List.length hr
  rw [List.length_replicate] at hl
  rw [hl]
  exact hr

private theorem restore_zero (w : Word) : restore 0 w = w := by
  simp [restore]

private theorem restore_block (i : Fin 3) (a : Word) (b : Bool) :
    restore i (a ++ List.replicate (i.val + 1) (some b)) =
      a ++ (List.replicate i.val none ++ [some b]) := by
  have he : (a ++ List.replicate (i.val + 1) (some b)).drop
      (a.length + (i.val + 1) - 1) = [some b] := by
    rw [List.replicate_succ', ← List.append_assoc]
    rw [show a.length + (i.val + 1) - 1 = (a ++ List.replicate i.val (some b)).length by simp]
    rw [List.drop_left]
  unfold restore
  rw [List.length_append, List.length_replicate, Nat.add_sub_cancel, List.take_left, he,
      List.append_assoc]

private theorem restore_singleton {more a : Word} {b : Bool}
    (hm : ∀ c : Bool, some c ∈ more → c = b) (he : more = [] ∨ Ends b more)
    (ht : ∀ x ∈ parts b 0 more, x = 1) :
    ∃ i : Fin 3, restore i (a ++ some b :: List.replicate more.length (some b)) =
      a ++ some b :: more := by
  exact ⟨0, by rw [restore_zero, ← c_format hm he ht]⟩

theorem d_format {more a : Word} {b : Bool} {t : ℕ}
    (hm : ∀ c : Bool, some c ∈ more → c = b) (he : more = [] ∨ Ends b more)
    (ht : parts b 0 more = [] ∨ tailOK t (parts b 0 more) = true) :
    ∃ i : Fin 3, restore i (a ++ some b :: List.replicate more.length (some b)) =
      a ++ some b :: more := by
  rcases ht with hz | ht
  · exact restore_singleton hm he (by simp [hz])
  unfold tailOK at ht
  split at ht
  · exact restore_singleton hm he (by simpa [List.all_eq_true] using ht)
  cases hrev : (parts b 0 more).reverse with
  | nil => simp [hrev] at ht
  | cons x v =>
    simp only [hrev, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at ht
    have hp := congrArg List.reverse hrev
    simp only [List.reverse_reverse, List.reverse_cons] at hp
    have hw := (recover_zero hm he).symm
    rw [hp, row_append, row_ones b (by simpa using ht.2)] at hw
    let i : Fin 3 := ⟨x-1,by have := ht.1; omega⟩
    have hw' : more = List.replicate v.reverse.length (some b) ++
        (List.replicate i.val none ++ [some b]) := by
      rw [hw]
      simp [rowWord,i]
    have hn : more.length = v.reverse.length + (i.val+1) := by simp [hw']
    refine ⟨i,?_⟩
    rw [hn, List.replicate_add, ← List.cons_append, ← List.append_assoc, restore_block,
        List.append_assoc, List.cons_append, ← hw']

end Seaweed.Cert
