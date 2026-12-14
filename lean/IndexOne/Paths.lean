import IndexOne.Parity
import IndexOne.Graph

namespace Seaweed

theorem path_append {u v : Word} (h : Joint u v) :
    Path (u ++ v) ↔ Path u ∧ Path v := by
  rw [Path, connected_append h, total_two_iff h, Path, Path]
  exact and_and_and_comm

theorem path_swap (w : Word) : Path (swap w) ↔ Path w := by
  rw [Path, connected_swap, total_swap, Path]

theorem path_reverse (w : Word) : Path w.reverse ↔ Path w := by
  rw [Path, connected_reverse, total_reverse, Path]

end Seaweed
