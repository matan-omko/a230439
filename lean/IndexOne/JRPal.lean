import IndexOne.TypeC
/-! Invariant Boolean functions on finite rows. -/
namespace Seaweed.JR

def Pal (n : ℕ) (f : ℕ → Bool) := ∀ i < n, f (n-1-i) = f i

def Flat : List ℕ → (ℕ → Bool) → Prop
  | [], _ => True
  | n::ns, f => Pal n f ∧ Flat ns (fun i => f (n+i))

def Conn (x y : List ℕ) : Prop :=
  ∀ f, Flat x f → Flat y f → ∀ i < max x.sum y.sum, f i = f 0

end Seaweed.JR
