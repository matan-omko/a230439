import IndexOne.GradedPairing
import IndexOne.LineTrace
import IndexOne.LineGraded
import IndexOne.LineGraph
import IndexOne.BCDTrace
import IndexOne.BCDGraded
import IndexOne.BCDGraph
import IndexOne.BCDFrame
import IndexOne.BCDTriples

/-!
# Lower-bound data for the four classical matrix models

In the folded families, the trace on the diagonal is twice the Cartan
pairing. The opposite-root pairing uses the same normalization.
-/
noncomputable section
namespace Seaweed.Standard
open Family

namespace Line

set_option maxHeartbeats 1200000 in
theorem lowerData (K : Type) [RCLike K] {r : ℕ} (p : Pair r) :
    Nonempty (LowerData K ↥(algebra K .A r p) (Family.spans K .A r p.1)
      (Family.spans K .A r p.2)) := by
  classical
  obtain ⟨R,skew,inv⟩ := DoubleForm.exists_cross
    (embed K p) (doubleTrace K p) (lagrangian K p) (trace_sym K p)
    (coords K p) (copy K p) (graph_eq K p) (cartPair K r) 1 one_ne_zero
    (fun x y => by rw [one_mul]; exact trace_cartan K p x y)
    (grade K p) (degree p) (degree_pos p) (grades K p)
  exact ⟨{
    D := { space := Both K p }
    ι := Signed p
    κ := Signed p
    I := Mid p.1
    J := Mid p.2
    e := coords K p
    i := embed K p
    inj := embed_injective K p
    C := copy K p
    graph := graph_eq K p
    P := cartPair K r
    sym := cartPair_sym K r
    R := R
    skew := skew
    inv := inv
    abelian := cartan_abelian K p
    u := midH K p.1
    v := midH K p.2
    α := midα K p.1
    β := midα K p.2
    left := frame K p.1
    right := frame K p.2
    triples := triples K p
    h := grade K p
    dx := degree p
    dy := degree p
    pos := degree_pos p
    neg := degree_pos p
    first := first_mem K p
    second := second_mem K p
    grades := grades K p }⟩

end Line

namespace Fold

set_option maxHeartbeats 1200000 in
theorem lowerData (K : Type) [RCLike K] (X : Family) (hx : X ≠ .A) {r : ℕ}
    (hr : X.startsAt ≤ r) (p : Pair r) :
    Nonempty (LowerData K ↥(algebra K X r p) (Family.spans K X r p.1)
      (Family.spans K X r p.2)) := by
  classical
  obtain ⟨R,skew,inv⟩ := DoubleForm.exists_cross
    (embed K X hx hr p) (doubleTrace K X p) (lagrangian K X hx hr p)
    (trace_sym K X p)
    (coords K X hx hr p) (copy K X p)
    (graph_eq K X hx hr p) (cartPair K r) 2 two_ne_zero
    (trace_cartan K X hx hr p)
    (grade K X hx hr p) (degree K X hx hr p) (degree_pos K X hx hr p) (grades K X hx hr p)
  exact ⟨{
    D := { space := Both K X p }
    ι := Signed X p
    κ := Signed X p
    I := Mid X p.1
    J := Mid X p.2
    e := coords K X hx hr p
    i := embed K X hx hr p
    inj := embed_injective K X hx hr p
    C := copy K X p
    graph := graph_eq K X hx hr p
    P := cartPair K r
    sym := cartPair_sym K r
    R := R
    skew := skew
    inv := inv
    abelian := cartan_abelian K X hx hr p
    u := midH K X p.1
    v := midH K X p.2
    α := midα K X p.1
    β := midα K X p.2
    left := frame K X hx hr p.1 (orthogonal X hx p.1)
    right := frame K X hx hr p.2 (orthogonal X hx p.2)
    triples := triples K X hx hr p
    h := grade K X hx hr p
    dx := degree K X hx hr p
    dy := degree K X hx hr p
    pos := degree_pos K X hx hr p
    neg := degree_pos K X hx hr p
    first := first_mem K X hx hr p
    second := second_mem K X hx hr p
    grades := grades K X hx hr p }⟩

end Fold

end Seaweed.Standard
