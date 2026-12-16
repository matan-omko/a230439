# Frobenius seaweeds in types A, B, C and D (OEIS A230439)

**Matan Sokolovsky** · [Paper (PDF)](https://matan-omko.github.io/a230439/IndexOne-proof.pdf) · [Website](https://matan-omko.github.io/a230439/) · [Source](https://github.com/matan-omko/a230439)

Let $N_X(r)$ count the ordered pairs $(S,T)$ of simple-root subsets of a split simple Lie algebra of type $X_r$ whose standard seaweed $\mathfrak p_S\cap\mathfrak p_T^-$ is Frobenius (index zero). In type A, $N_A(r)=F(r+1)$ is [A230439](https://oeis.org/A230439): ordered pairs of compositions of $n$ whose two block reversals multiply to an $n$-cycle, $F(1),F(2),\dots=1,2,6,14,34,68,150,296,586,1140,\dots$

**Theorem.** With type A series $E,M$ and, for each family, terminal series $H_X,L_X$,

$$\sum_{r\ge0}N_X(r)z^r=H_X(z)+\frac{2L_X(z)E(z)}{1-M(z)}.$$

$M(\rho)=1$ has a unique positive root, $\lambda=1/\rho$, and for all four families, with common $0<\theta<1$ and $B$,

$$\left|N_X(r)/\lambda^r-C_X\right|\le B\theta^r,\qquad C_X=\frac{2L_X(\rho)E(\rho)}{\rho M'(\rho)}>0,$$

with a simple dominant pole and no other singularity on a common larger disk. Hence $N_X(r)/N_Y(r)\to L_X(\rho)/L_Y(\rho)$, and $N_B=N_C$ term by term. Lean proves all of this from the matrix Lie algebras, with $\lambda>1.74$; a separate certified computation gives $1.748648520<\lambda<1.7486485248$.

**Prior work.** The index formula is due to Tauvel–Yu and Joseph; only its formal proof is new here. Panyushev–Yakimova introduced the type C and D meander graphs and showed that the B and C indices agree. The type A growth rate $\lambda\approx1.748648$ was conjectured by Elashvili and Jibladze and appears in a 2023 talk by Jibladze on joint work with Elashvili and Zagier. New here are a proof of the asymptotics, their extension to types B, C and D, the exact counts and the Lean formalization. References are in the paper.

## Contents

| Path | What |
|---|---|
| [`paper/`](https://github.com/matan-omko/a230439/tree/main/paper) | Manuscript: Typst source `proof.typ`, figure source `diagram.py` |
| [`lean/`](https://github.com/matan-omko/a230439/tree/main/lean) | Lean 4 proof, end-to-end statement files, the $\lambda$ interval computation in `numerics/` |
| [`code/`](https://github.com/matan-omko/a230439/tree/main/code) | Exact counts for `--type A\|B\|C\|D`: modular solver, CRT driver, interval certificates |
| [`data/`](https://github.com/matan-omko/a230439/tree/main/data) | `values.csv` ($F(n)$, $n\le200$), `values-BC.csv` ($N_B=N_C$, $r\le80$), `values-D.csv` ($2\le r\le80$) |

## Build and run

```sh
(cd paper && python3 diagram.py && typst compile proof.typ IndexOne-proof.pdf)   # Typst 0.15, ReportLab
(cd lean && lake exe cache get && lake build && lake env lean Audit.lean)          # Lean 4.19.0 via elan
python3 code/a230439.py --type D 40                                                # g++ with OpenMP, AVX2
python3 code/a230439.py --test                                                     # all types through rank 32
```

Type A values for $n\le100$ match the [OEIS b-file](https://oeis.org/A230439/b230439.txt), and for $n\le111$ the table in Jibladze's [MathOverflow question](https://mathoverflow.net/q/146802); the rest come from `code/`. The values are not inputs to the proof.

## Credits and license

OpenAI ChatGPT/Codex and Anthropic Claude assisted with the proof, formalization, code, computations and writing. Code: [MIT](https://github.com/matan-omko/a230439/blob/main/LICENSE). Manuscript (`paper/`): [CC BY 4.0](https://github.com/matan-omko/a230439/blob/main/paper/LICENSE). Citation metadata: [`CITATION.cff`](https://github.com/matan-omko/a230439/blob/main/CITATION.cff).
