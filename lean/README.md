# Index-one pairs of compositions

The theorem proves a pure exponential asymptotic with an exponentially small relative error. Read [the proof](IndexOne-proof.pdf) for the generating function and the combinatorial argument.

The Lean project uses **Lean 4.19.0** and **Mathlib v4.19.0**. All proofs, including the finite witness check, are included. The input to the counting theorem consists of two arbitrary cut sets and the single-orbit condition on the product of their block reversals.

## Verify

With Git and the Lean toolchain manager Elan installed, run the following from the unpacked directory containing `lakefile.toml`. The first run needs network access for dependencies.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

The finite certificate in `IndexOne/Kernel.lean` can take a few minutes to check. The audit prints the input definition, the root equation, the prefactor and the theorem statements, followed by the axioms they depend on. The expected axiom set is `[propext, Classical.choice, Quot.sound]`. There are no placeholders, custom axioms or native evaluation shortcuts.

For an optional fresh, sequential check using a temporary output directory, run `lake env bash replay.sh`. The file [verification.txt](verification.txt) contains the captured output from a clean sequential check. A Lake build and a separate audit using the same Mathlib release gave the same theorem and axiom reports. No compiled proof artifacts or third-party dependencies are bundled.

## The result

Let $F(n)$ be the ordered-pair count on $n$ vertices. A joint is a pair of consecutive internal gaps cut in opposite rows. Give a piece on $k+1$ vertices weight $z^k$. Count index-one pieces without a joint by $G$, those beginning with a cut in the first row by $E$, and those counted by $E$ that also end in a cut in either row by $M$.

$$
\sum_{n\ge1}F(n)z^n=zG(z)+\frac{2zE(z)^2}{1-M(z)}.
$$

There is exactly one positive $\rho$ with $M(\rho)=1$. For $\lambda=1/\rho$ and $c=2E(\rho)^2/M'(\rho)>0$, there are $0<\theta<1$ and $C\ge0$ such that

$$
\left|F(n)/\lambda^n-c\right|\le C\theta^n \qquad (n\ge1).
$$

The Lean formula for the prefactor uses $\sum_k kM_k\rho^k=\rho M'(\rho)$. The shift from gap count to vertex count is included in the theorem.

## Start here in the source

| File | Content |
|---|---|
| [Pairs.lean](IndexOne/Pairs.lean) | `Seaweed.indexOnePairs`, the original count on all pairs of compositions, and elimination of common cuts |
| [Words.lean](IndexOne/Words.lean), [Base.lean](IndexOne/Base.lean) | Cut words, connectivity, odd parts and auxiliary counts |
| [Orbit.lean](IndexOne/Orbit.lean), [Flip.lean](IndexOne/Flip.lean), [Link.lean](IndexOne/Link.lean) | The single-orbit condition is equivalent to connectivity and two odd blocks |
| [Paths.lean](IndexOne/Paths.lean), [Counting.lean](IndexOne/Counting.lean) | Path factorization at a joint and the two renewal recurrences |
| [Tiles.lean](IndexOne/Tiles.lean), [Radius.lean](IndexOne/Radius.lean) | Growth bound on irreducible pieces, convergence and root uniqueness |
| [Kernel.lean](IndexOne/Kernel.lean), [Lower.lean](IndexOne/Lower.lean) | 925 witnesses checked by `decide +kernel`, a rational lower bound and the intermediate value argument |
| [Exponential.lean](IndexOne/Exponential.lean) | A general renewal theorem proved by a contraction of power series coefficients |
| [Asymptotics.lean](IndexOne/Asymptotics.lean) | `Seaweed.main_result`, including the exponential estimate, the ratio limit and the root limit |
| [Pole.lean](IndexOne/Pole.lean) | `Seaweed.dominant_pole`, a continuation to a larger disk with exactly one singularity, of order −1 |

The internal sequence `Seaweed.F k` counts gap words of length $k$. In the notation of the question this is $F(k+1)$. The final theorem uses `Seaweed.indexOnePairs n` at the original index $n$. Only positive sizes are relevant.

## Additional numerical checks

The formal result proves $\lambda>1.74$. A separate outward-rounded integer computation gives

$$
1.748648520 < \lambda < 1.7486485248.
$$

The refined bounds do not enter the Lean proof. The method and its rigorous treatment of omitted states and rounding are in [Fold.md](numerics/Fold.md). Use Python 3 and a C++17 compiler with unsigned 128-bit integer support, such as GCC on x86-64. The large calculation retains 1,492,611 states. Keep assertions enabled.

```sh
cd numerics
python3 sanity.py
python3 coarse.py
python3 crosscheck.py
g++ -O3 -std=c++17 Fold.cpp -o fold
./fold
```

- `sanity.py` checks all ordered pairs through size 10 and the renewal counts against the supplied first 16 values.
- `coarse.py` independently proves $1.74<\lambda<1.76$ by prefix and suffix enumeration with exact rational bounds.
- `crosscheck.py` compares the first 40 coefficients of $M$ from two different constructions.
- `Fold.cpp` checks the eight-decimal enclosure. Its output is in `Fold.log`.

The proof note can be regenerated with Typst 0.15 using `typst compile note/proof.typ IndexOne-proof.pdf`. The included vector diagram can be rebuilt from within `note` using Python and ReportLab with `python3 diagram.py`.
