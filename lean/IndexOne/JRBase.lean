import IndexOne.TypeD
/-! Row symmetry and shared notation for the terminal reduction. -/
namespace Seaweed.JR
open TypeC TypeD

theorem C_swap (n : ℕ) (xs ys : List ℕ) : accepts n xs ys = accepts n ys xs := by
  cases xs with
  | nil => cases ys <;> simp [accepts]
  | cons x xs =>
    cases ys with
    | nil => simp [accepts]
    | cons y ys =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [accepts]
        rcases lt_trichotomy x y with h | rfl | h
        · simp [h,not_lt.mpr h.le,C_swap n xs (shrink x y ys)]
        · simp
        · simp [h,not_lt.mpr h.le,C_swap n (shrink y x xs) ys]

theorem D_swap (t n : ℕ) (xs ys : List ℕ) : reduce t n xs ys = reduce t n ys xs := by
  cases xs with
  | nil => cases ys <;> simp [reduce]
  | cons x xs =>
    cases ys with
    | nil => simp [reduce]
    | cons y ys =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [reduce]
        rcases lt_trichotomy x y with h | rfl | h
        · simp [h,not_lt.mpr h.le,D_swap t n xs (shrink x y ys)]
        · simp
        · simp [h,not_lt.mpr h.le,D_swap t n (shrink y x xs) ys]

end Seaweed.JR
