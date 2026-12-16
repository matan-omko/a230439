import IndexOne.ExposureDefs
/-! Elementary facts about the cuts of a partial row. -/
namespace Seaweed.Cert
open TypeC

theorem parts_le (b : Bool) (d : ℕ) (w : Word) : (parts b d w).sum ≤ d + w.length := by
  induction w generalizing d with
  | nil => simp [parts]
  | cons a w ih =>
    simp only [parts, List.length_cons]
    split
    · rw [List.sum_cons]
      have := ih 0
      omega
    · have := ih (d+1)
      omega

theorem parts_append (b : Bool) (d : ℕ) (u v : Word) :
    parts b d (u ++ v) =
      parts b d u ++ parts b (d+u.length-(parts b d u).sum) v := by
  induction u generalizing d with
  | nil => simp [parts]
  | cons a u ih =>
    simp only [List.cons_append, parts, List.length_cons]
    split
    · rw [List.cons_append, List.sum_cons, ih 0]
      congr 3
      omega
    · rw [ih (d+1), show d + (u.length+1) = d+1+u.length by omega]

theorem parts_prefix {p w : Word} (h : p <+: w) (b : Bool) :
    parts b 0 p <+: parts b 0 w := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨_,(parts_append b 0 p v).symm⟩

theorem sum_ends {b : Bool} {w : Word} (he : Ends b w) :
    (parts b 0 w).sum = w.length := by
  obtain ⟨p,rfl⟩ := List.getLast?_eq_some_iff.mp he
  rw [parts_append, List.sum_append, List.length_append]
  simp only [parts, if_true, List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  have := parts_le b 0 p
  omega

theorem parts_none (b : Bool) (d : ℕ) (w : Word) :
    parts b d w = [] ↔ some b ∉ w := by
  induction w generalizing d with
  | nil => simp [parts]
  | cons a w ih =>
    by_cases h : a = some b
    · simp [parts,h]
    · simp [parts,h,Ne.symm h,ih]

theorem live_prefix {b : Bool} {w : Word} (h : (parts b 0 w).sum = w.length) :
    w = [] ∨ Ends b w := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton u a _ =>
    right
    by_cases e : a = some b
    · simp [Ends, e]
    rw [parts_append, List.sum_append, List.length_append] at h
    simp [parts,e] at h
    have := parts_le b 0 u
    omega

theorem row_split (b : Bool) (w : Word) :
    ∃ p v : Word, w = p ++ v ∧ (p = [] ∨ Ends b p) ∧ some b ∉ v ∧
      p.length = (parts b 0 w).sum := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],[],rfl,Or.inl rfl,by simp,rfl⟩
  | append_singleton u a ih =>
    by_cases e : a = some b
    · have h : Ends b (u ++ [a]) := by simp [Ends, e]
      exact ⟨_,[],(List.append_nil _).symm,Or.inr h,by simp,(sum_ends h).symm⟩
    obtain ⟨p,v,hp,he,hn,hl⟩ := ih
    refine ⟨p,v ++ [a], by simp [hp],he,by simp [hn,Ne.symm e],?_⟩
    rw [parts_append, List.sum_append, hl]
    simp [parts,e]

theorem parts_swap (b : Bool) (d : ℕ) (w : Word) :
    parts b d (swap w) = parts (!b) d w := by
  induction w generalizing d with
  | nil => simp [swap,parts]
  | cons a t ih =>
    change parts b d (Option.map Bool.not a :: swap t) = _
    cases a with
    | none => simp [parts,ih]
    | some c => cases c <;> cases b <;> simp [parts,ih]

theorem parts_ended (b : Bool) (d : ℕ) (u v : Word) :
    parts b d (u ++ some b :: v) =
    parts b d u ++ (d + u.length - (parts b d u).sum + 1) :: parts b 0 v := by
  rw [parts_append]
  simp only [parts, if_true]

theorem parts_pos {b : Bool} {d : ℕ} {w : Word} : ∀ x ∈ parts b d w, 0 < x := by
  induction w generalizing d with
  | nil => simp [parts]
  | cons a w ih =>
    simp only [parts]
    split
    · simp only [List.forall_mem_cons]; exact ⟨Nat.succ_pos _,ih⟩
    · exact ih

end Seaweed.Cert
