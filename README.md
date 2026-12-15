# Index-one pairs of compositions

**Matan Sokolovsky** · [Proof (PDF)](paper/IndexOne-proof.pdf) · [Typst source](paper/proof.typ) · [Lean formalization](lean/) · [Data](data/values.csv) · [Code](code/) · [Website](https://matan-omko.github.io/a230439/)

Let $F(n)$ count the ordered pairs $(a,b)$ of compositions of $n$ whose meander graph is a single path. This is [OEIS A230439](https://oeis.org/A230439).

A composition $a$ of $n$ cuts $\{1,\dots,n\}$ into consecutive blocks. Let $\sigma_a$ be the involution that reverses every block, $\sigma_a(i)=s+e-i$ for $i\in[s,e]$. The pair $(a,b)$ has *index one* when $\sigma_a\sigma_b$ is a single $n$-cycle, with fixed points counted as cycles. Equivalently, draw the arcs $i$ — $\sigma_a(i)$ above a line and $i$ — $\sigma_b(i)$ below it; the resulting graph is one path through all $n$ points. Index-one pairs are the Frobenius seaweed subalgebras of $\mathfrak{sl}_n$ (Dergachev–Kirillov).

$$
F(1),F(2),\dots = 1,\ 2,\ 6,\ 14,\ 34,\ 68,\ 150,\ 296,\ 586,\ 1140,\ \dots
$$

## Main result

From [the proof](paper/IndexOne-proof.pdf), page 1:

> **Theorem.** For the explicit series $E$ and $M$ defined on page 2, there is a unique positive solution $\rho$ of $M(\rho)=1$. Set
>
> $$\lambda = \frac{1}{\rho}, \qquad c = \frac{2E(\rho)^2}{M'(\rho)} > 0.$$
>
> There are constants $C \ge 0$ and $0 < \theta < 1$ such that for every $n \ge 1$,
>
> $$\left|\frac{F(n)}{\lambda^n} - c\right| \le C\theta^n.$$
>
> In particular $F(n) \sim c\lambda^n$, and both $F(n)^{1/n}$ and $F(n+1)/F(n)$ tend to $\lambda$. The generating function has no other singularity on $|z| = \rho$.

The series come from splitting a pair at its first *joint*, a pair of consecutive internal gaps cut in opposite rows. In the proof's notation (page 2), with $G$, $E$, $M$ counting irreducible pieces,

$$
\sum_{n\ge1}F(n)z^n = zG(z) + \frac{2zE(z)^2}{1-M(z)}.
$$

The Lean theorem `Seaweed.main_result` proves $\lambda > 87/50 = 1.74$. A separate integer computation outside Lean (page 5 and [`lean/numerics/Fold.md`](lean/numerics/Fold.md)) gives

$$
1.748648520 < \lambda < 1.7486485248.
$$

## Lean formalization

[`lean/`](lean/) is a Lean 4.19.0 / Mathlib v4.19.0 project. Its [README](lean/README.md) maps the files to the proof. The main theorem `Seaweed.main_result` is stated about `Seaweed.indexOnePairs n`, the count over all ordered pairs of cut sets with the single-orbit condition, and has no hypotheses. `Seaweed.dominant_pole` proves the meromorphic continuation with a single pole of order one. The sources contain no `sorry`, no `native_decide` and no custom axioms; `Audit.lean` prints the axioms used (`propext`, `Classical.choice`, `Quot.sound`). [`lean/verification.txt`](lean/verification.txt) is the recorded output of a clean sequential check.

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

`lean/SHA256SUMS` covers the files as originally packaged; run `sha256sum -c SHA256SUMS` inside `lean/`. `lean/numerics/` holds the separate numerical checks (Python and C++) described on page 5 of the proof.

## Data

[`data/values.csv`](data/values.csv) lists $F(n)$ for $1 \le n \le 144$ (columns `n,F`), for example

$$
F(144) = 726353514721986549082965012102784006.
$$

The values for $n \le 100$ match the [OEIS b-file](https://oeis.org/A230439/b230439.txt), and those for $n \le 120$ match an earlier independent computation. The values for $121 \le n \le 144$ were computed by the solver in [`code/`](code/): residues modulo several 21- and 24-bit primes, combined by CRT through 140 and by the renewal-interval lift in [`code/renewal.md`](code/renewal.md) for 141 to 144, and cross-checked against a separate run modulo 16777121, a prime not used in the reconstruction ([`code/crt/144.16777121`](code/crt/144.16777121)). The values for $n \le 9$ were checked by brute-force enumeration of all pairs. All of these values are numerical results and are not inputs to the proof.

## Code

[`code/`](code/) contains the modular solver (C++17, OpenMP, AVX2), the saved residues and the Python scripts that reconstruct the exact table. Its [README](code/README.md) describes the algorithm, costs, and the status of the computation toward $n=200$.

## Reproduce the site

Run from the repository root with Python 3.8 or later.

```sh
python3 docs/build.py
python3 -m http.server 8000 --directory docs/_site
```

The [build notes](docs/README.md) describe the site.

## References

- V. Dergachev and A. Kirillov, Index of Lie algebras of seaweed type, *J. Lie Theory* 10 (2000).
- D. Panyushev, Inductive formulas for the index of seaweed Lie algebras, *Mosc. Math. J.* 1 (2001).
- M. Duflo and R. W. T. Yu, On compositions associated to Frobenius parabolic and seaweed subalgebras of sl_n, *J. Lie Theory* 25 (2015), [arXiv:1409.7554](https://arxiv.org/abs/1409.7554).

## Citation and credits

See [CITATION.cff](CITATION.cff). Original code is [MIT licensed](LICENSE) and the [article](paper/LICENSE) is CC BY 4.0. [KaTeX](docs/katex/LICENSE) is distributed under its own license. OpenAI ChatGPT/Codex and Anthropic Claude assisted with the proof, formalization, computations and writing.
