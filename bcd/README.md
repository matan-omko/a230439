# Types B, C, D

[PROBLEM.md](PROBLEM.md) defines $F_X(r)$: ordered pairs $(S,T)$ of simple-root subsets whose standard seaweed $\mathfrak p_S\cap\mathfrak p^-_T$ in $\mathfrak{so}_{2r+1}$, $\mathfrak{sp}_{2r}$, $\mathfrak{so}_{2r}$ is Frobenius. [seaweed.py](seaweed.py) is the brute-force reference from the definition.

## Claims

- **Model.** Cut each row at the omitted roots. B, C: exactly one row is full, the other ends $k\ge1$ early; Frobenius iff every component of the meander on $r$ vertices is a path with exactly one of the last $k$ vertices. D: same with pins on the deficit $t\ge2$ (last vertex free for odd $t$), a sign on full rows, plus a two-full-rows term $[2\mid r]\,2F_A(r/2)$.
- **$F_B=F_C$**, pair by pair: the B and C index formulas agree (Panyushev–Yakimova, arXiv:1601.00305).
- **Asymptotics.** With the type A $\rho$ ($M(\rho)=1$, $\lambda=1/\rho\approx1.74864852$) and some $0<\theta<1$: $F_X(r)=c_X\lambda^r(1+O(\theta^r))$, no polynomial factor, with $c_{B}=c_C=2L(\rho)E(\rho)/(\rho M'(\rho))$ and $c_D=2I(\rho)E(\rho)/(\rho M'(\rho))$. $L$, $I$ count joint-free boundary pieces starting with a given cut; $E,M$ are the type A series. Both come from a last-joint renewal $\sum F_X z^r=H+2LE/(1-M)$ (D: $J+2IE/(1-M)$).

Proofs: [PROOF-B-C.md](PROOF-B-C.md), [PROOF-D.md](PROOF-D.md). Values: [`data/values-BC.csv`](../data/values-BC.csv) ($F_B=F_C$, $r\le80$), [`data/values-D.csv`](../data/values-D.csv) ($2\le r\le80$).

## What is proved where

- **Lean** (`lean/IndexOne/`): `TypeC.lean`, `TypeD.lean` prove the estimate and the simple dominant pole (`Seaweed.TypeC/TypeD.main_result`, `.dominant_pole`) for the count of the finite last-joint model. `TypeB.lean` restates them for pairs of root-indicator compositions, via `Marked.lean` (gluing of one-pin components). They reuse the type A finite witnesses and analytic lemmas. The type A files changed only by generalization: `irred_bound_k` (any budget of odd parts), `Renewal.exponential_boundary` (independent numerator factor; `Renewal.exponential` is its special case), and five `private` declarations made public. `Seaweed.main_result` is unchanged.
- **Paper only**: the Lie-algebra-to-model correspondence (index formulas, reduction, last-joint bijection) and completeness of the finite terminal code used as an existential certificate in Lean.

## Status

- **The B/C/D Lean has never been compiled.** It contains no `sorry`, `admit`, `axiom` or `native_decide` (grep). Only `Marked.lean` was checked standalone (Lean 4.19.0 + Std).
- Values: brute force from the definition agrees pair by pair with the model for all pairs at $r\le4$ (B/C 340, D 336); $F_B=F_C$ for $r\le7$ is twice Table 1 of Panyushev–Yakimova. Beyond that, modular DPs (the type A solver with B/C/D boundary rules) with CRT over 24-bit primes, the number of primes fixed by proved per-cell bounds. Three separate implementations of the B/C count (B, C, and the B/C channel of D) agree through $r=70$; through 80, D's two deficit-parity channels match B's per-deficit table (to 78) and totals (to 80). $F_D$ beyond $r=4$ rests on its own DP and the identity $F_D=X+2K_e(r)-K_o(r-1)+2H$ (PROOF-D.md).

## Check the Lean (Lean 4.19.0 / Mathlib v4.19.0 via elan)

```sh
cd lean && lake exe cache get && lake build && lake env lean Audit.lean
```

`lake build` now includes the B/C/D modules; `lake build IndexOne.Asymptotics IndexOne.Pole` checks type A alone. `Audit.lean` prints the axioms of the A, B, C, D main theorems; expected `[propext, Classical.choice, Quot.sound]`.

## Exact values

`python3 code/a230439.py --type {A,B,C,D} N [--gpu]` prints exact $F_X(1..N)$; `python3 code/a230439.py --test` checks all four types against `data/` (see `code/README.md` for the boundary policies and the renewal-interval certificate: 7 primes for B/C/D at $r=200$). One set of passes serves B, C and D.

Not yet run: the rank-8 brute-force check against the Lie definition, and any $r>100$. At $r=200$ the B/C/D passes are projected at 68–285 GiB RAM, beyond a laptop.
