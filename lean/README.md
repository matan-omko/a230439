# Lean proof

Lean 4.19.0 and Mathlib v4.19.0 (pinned in `lake-manifest.json`). Everything depends only on
`propext`, `Classical.choice` and `Quot.sound`: no `sorry`, no custom axioms, no native evaluation.

```sh
lake exe cache get
lake build
lake env lean Audit.lean          # statements and axiom reports
lake env lean EndToEnd.lean       # type A, stated with literal matrices and block reversals
lake env lean EndToEndBCD.lean    # B/C/D, stated with x^T J + J x = 0 and coordinate flags
```

The 925-witness certificate in `IndexOne/Kernel.lean` takes a few minutes. The
[Lean workflow](../.github/workflows/lean.yml) runs the same commands on GitHub.

## Theorem map

Names are in `Seaweed` unless qualified otherwise. Rows are Boolean words of length $r$; true marks
an omitted simple root (a cut in type A, where the size is $r+1$).

| Claim | Theorem | File |
|---|---|---|
| Index $=\operatorname{codim}(U+V)+\dim(U\cap V)$, all four families, any field of characteristic 0 | `Standard.matrix_index`, `Standard.rank_formula` | `MatrixCanonical`, `MatrixRank` |
| B/C/D intersection = form equation + two flags | `Standard.standard_flags` | `MatrixRank` |
| Type A: Frobenius iff one orbit of the two block reversals | `Standard.Line.parabolic_orbit` | `LineCanonical` |
| Frobenius iff the executable test; counts | `Standard.matrix_frobenius`, `Standard.count_frobenius`, `Standard.canonical` | `MatrixCanonical`, `MatrixRank` |
| B and C have the same index on every pair | `Standard.bc_index_eq`, `TypeB.equal_C` | `MatrixCanonical`, `TypeB` |
| Terminal codes complete; splitting at a joint | `Cert.c_complete`, `Cert.d_complete`, `JR.C_joint`, `JR.D_joint` | `TerminalCodes`, `JointReduction` |
| D crossings $=2F(r/2)$ | `TypeD.crossing_count` | `Unified` |
| $N_X=H_X+2L_XE/(1-M)$; comparison identity | `Boundary.generating_function`, `Boundary.comparison` | `Boundary` |
| Unique root of $M(\rho)=1$, $\lambda>1.74$ | `lower`, `unique_positive_root`, `growth_lower` | `Lower`, `Asymptotics` |
| Estimate, simple pole, ratio limits | `Boundary.estimate`, `Boundary.dominant_pole`, `Boundary.relative_limit` | `Boundary` |
| All four families with common $\theta,B,R$ | `Family.unified` | `Unified` |
| Type A at vertex index $n$ | `main_result`, `dominant_pole`, `TypeA.prefactor_eq` | `Asymptotics`, `Pole`, `Unified` |
| End-to-end statements | `A230439.count`, `A230439.BCD.count` | `EndToEnd.lean`, `EndToEndBCD.lean` |

$U$ and $V$ are the explicit arc and tail spans of the paper's section 02; their identification with
Kostant cascade spans is the standard computation recalled there and is not formalized.
The proof is sketched in the paper (`../paper/proof.typ`, sections 03–08).

## numerics/

`Fold.cpp` certifies $1.748648520<\lambda<1.7486485248$ in outward-rounded integer arithmetic
(about 25 s, 0.7 GB); `Fold.md` is its proof. It is not a premise of the Lean theorems.

```sh
cd numerics && g++ -O3 -std=c++17 Fold.cpp -o fold && ./fold
```
