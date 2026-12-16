# Index-one pairs of compositions (OEIS A230439)

**Matan Sokolovsky** · [Proof (PDF)](https://matan-omko.github.io/a230439/IndexOne-proof.pdf) · [Website](https://matan-omko.github.io/a230439/) · [Source](https://github.com/matan-omko/a230439)

A composition $a$ of $n$ cuts $\{1,\dots,n\}$ into consecutive blocks; let $\sigma_a$ reverse every block. $F(n)$ is the number of ordered pairs $(a,b)$ of compositions of $n$ for which $\sigma_a\sigma_b$ is a single $n$-cycle, equivalently whose meander graph is one path ([A230439](https://oeis.org/A230439); the Frobenius seaweed subalgebras of $\mathfrak{sl}_n$). $F(1),F(2),\dots = 1, 2, 6, 14, 34, 68, 150, 296, 586, 1140, \dots$

**Theorem.** Splitting a pair at its first joint gives $\sum_{n\ge1}F(n)z^n = zG(z) + 2zE(z)^2/(1-M(z))$ for explicit series $G,E,M$. $M(\rho)=1$ has a unique positive root; with $\lambda=1/\rho$ and $c=2E(\rho)^2/M'(\rho)>0$ there are $C\ge0$ and $0<\theta<1$ with

$$\left|F(n)/\lambda^n - c\right| \le C\theta^n \qquad (n\ge1),$$

so $F(n)\sim c\lambda^n$, and $\rho$ is the only singularity on $|z|=\rho$. Lean proves $\lambda>1.74$; a separate integer computation gives $1.748648520<\lambda<1.7486485248$.

## Contents

| Path | What |
|---|---|
| [`paper/`](https://github.com/matan-omko/a230439/tree/main/paper) | Manuscript: Typst source `proof.typ` and figure source `diagram.py` |
| [`lean/`](https://github.com/matan-omko/a230439/tree/main/lean) | Lean 4 formalization (`Seaweed.main_result`, `Seaweed.dominant_pole`) and the numerics cited on page 5 |
| [`code/`](https://github.com/matan-omko/a230439/tree/main/code) | Exact computation of $F(1..N)$: modular solver + CRT driver |
| [`data/values.csv`](https://github.com/matan-omko/a230439/blob/main/data/values.csv) | $F(n)$ for $n\le200$ |
| [`bcd/`](bcd/README.md) | Types B, C, D: model, proofs, values to rank 80; Lean modules `IndexOne/Type{B,C,D}.lean` (not yet compiled) |

## Build and run

**Manuscript** (Typst 0.15, Python with ReportLab for the figure; CI publishes the PDF):

```sh
cd paper && python3 diagram.py && typst compile proof.typ IndexOne-proof.pdf
```

**Lean proof** (Lean 4.19.0 / Mathlib v4.19.0 via elan; a few minutes with the Mathlib cache). The audit prints the theorem statements and their axioms: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry` or `native_decide`. See [`lean/README.md`](https://github.com/matan-omko/a230439/blob/main/lean/README.md) for the file map.

```sh
cd lean && lake exe cache get && lake build && lake env lean Audit.lean
```

**Exact values** (g++ with OpenMP, AVX2 CPU, Python 3; `--gpu` adds a CUDA path). Prints CSV `n,F` for $1\le N\le200$; see [`code/README.md`](https://github.com/matan-omko/a230439/blob/main/code/README.md) for the method and costs.

```sh
python3 code/a230439.py 100 > F100.csv
python3 code/a230439.py 60 | diff - <(head -61 data/values.csv) && echo OK    # test, ~10 s
```

The values for $n\le100$ match the [OEIS b-file](https://oeis.org/A230439/b230439.txt); those through 200 come from this code (CRT over 24-bit primes, 141–200 via the renewal interval). They are not inputs to the proof.

## Credits and license

OpenAI ChatGPT/Codex and Anthropic Claude assisted with the proof, formalization, code, computations and writing. Code: [MIT](https://github.com/matan-omko/a230439/blob/main/LICENSE). Manuscript (`paper/`): [CC BY 4.0](https://github.com/matan-omko/a230439/blob/main/paper/LICENSE). Citation metadata: [`CITATION.cff`](https://github.com/matan-omko/a230439/blob/main/CITATION.cff).

References: V. Dergachev and A. Kirillov, Index of Lie algebras of seaweed type, *J. Lie Theory* 10 (2000); D. Panyushev, Inductive formulas for the index of seaweed Lie algebras, *Mosc. Math. J.* 1 (2001); M. Duflo and R. W. T. Yu, On compositions associated to Frobenius parabolic and seaweed subalgebras of sl_n, *J. Lie Theory* 25 (2015), [arXiv:1409.7554](https://arxiv.org/abs/1409.7554).
