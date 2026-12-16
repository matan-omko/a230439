# Index-one pairs of compositions

The theorem proves a pure exponential asymptotic with an exponentially small relative error. Read [the proof](https://matan-omko.github.io/a230439/IndexOne-proof.pdf) for the generating function and the combinatorial argument.

The Lean project uses **Lean 4.19.0** and **Mathlib v4.19.0**. All proofs, including the finite witness check, are included. The input to the counting theorem consists of two arbitrary cut sets and the single-orbit condition on the product of their block reversals.

## Common rank theorem

Start at [MatrixCanonical.lean](IndexOne/MatrixCanonical.lean) for the matrix theorem and [Canonical.lean](IndexOne/Canonical.lean) for the root formula. `Seaweed.Family.canonical` joins the executable test, exact rank counts, two all-index formulas, generating functions and dominant-pole asymptotics for A, B, C and D. All inputs are pairs of length-$r$ Boolean rows. True means a cut or omitted root. The type A size is $r+1$. Low ranks contribute zero below 1 in B/C and below 2 in D.

[ClassicalIndex.lean](IndexOne/ClassicalIndex.lean) defines the index by coordinate-root ranks. [RootCounts.lean](IndexOne/RootCounts.lean) spells out the analytic conclusions in `Family.uniform`. [IndexPolynomial.lean](IndexOne/IndexPolynomial.lean) reconstructs the whole polynomial from $r+1$ odd evaluations. Its `recover_A` gives the original sequence at the constant term. [Executable.lean](IndexOne/Executable.lean) exposes the Boolean algorithms.

## From the matrix bracket

[MatrixSeaweed.lean](IndexOne/MatrixSeaweed.lean) defines four families by generating Lie subalgebras from explicit matrices. [Kirillov.lean](IndexOne/Kirillov.lean) defines the index to be the minimum stabilizer dimension. The Lie algebra of the empty type A pair is zero.

**Type A is complete over every field of characteristic zero.** Start with [LineCanonical](IndexOne/LineCanonical.lean). `Standard.Line.canonical` uses the intersection of the trace-zero upper and lower block parabolics in the original order. [LinePattern](IndexOne/LinePattern.lean) proves equality with the generated matrix algebra after interchanging the generator rows. [IndexDescent](IndexOne/IndexDescent.lean) extends the real proof via rational structure constants. [LineTheorem.lean](IndexOne/LineTheorem.lean) proves `Standard.Line.matrix_index` for every pair. Its `orbit` theorem identifies the existence of a nondegenerate Kirillov form with a single orbit for the product of block reversals. Theorems `count_nondegenerate`, `distribution` and `asymptotics` give the original count, the full distribution and the generating function with its dominant pole. The two inequalities are in [LineUpper](IndexOne/LineUpper.lean) and [LineLower](IndexOne/LineLower.lean).

**All four split families over every field of characteristic zero.** [MatrixCanonical](IndexOne/MatrixCanonical.lean) proves `Standard.matrix_index` on the intersection of the upper and lower parabolics in that order, with no restriction on the pair. `Standard.canonical` counts all indices and supplies the generating functions and asymptotics. [MatrixRank](IndexOne/MatrixRank.lean) also states the theorem as dimension minus maximum rank of the commutator matrix in any basis.

**B, C and D.** [BCDPattern](IndexOne/BCDPattern.lean) and [BCDStandardFlags](IndexOne/BCDStandardFlags.lean) identify the generated algebra by the form equation and two coordinate flags. [BCDFlagFork](IndexOne/BCDFlagFork.lean) checks the fork convention and isotropy. [BCDIndexTransport](IndexOne/BCDIndexTransport.lean) gives the index formula in Mathlib's split classical models.

[BCDUpper](IndexOne/BCDUpper.lean) and [BCDLower](IndexOne/BCDLower.lean) construct the two inputs of [LieIndexTheorem](IndexOne/LieIndexTheorem.lean). `Standard.matrix_split` supplies both for every pair over an `RCLike` field. `Standard.remainingData` consequently proves the earlier obligation in [MatrixTransfer](IndexOne/MatrixTransfer.lean). [BCDRational](IndexOne/BCDRational.lean) gives rational structure constants. `Standard.tyj` proves the previously assumed formula in [LieTransfer](IndexOne/LieTransfer.lean) for the standard matrix family over every characteristic-zero field.

## Verify

With Git and the Lean toolchain manager Elan installed, run the following in this directory. The first run needs network access for dependencies, pinned in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The finite certificate in `IndexOne/Kernel.lean` can take a few minutes to check. The audit prints the input definition, the root equation, the prefactor and the theorem statements, followed by the axioms they depend on. The expected axiom set is `[propext, Classical.choice, Quot.sound]`. There are no placeholders, custom axioms or native evaluation shortcuts.

No compiled proof artifacts or third-party dependencies are bundled.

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
| [TypeC.lean](IndexOne/TypeC.lean), [TypeB.lean](IndexOne/TypeB.lean), [Marked.lean](IndexOne/Marked.lean), [TypeD.lean](IndexOne/TypeD.lean) | Compiled finite models in types B, C, D. See [bcd/README.md](../bcd/README.md) |

The internal sequence `Seaweed.F k` counts gap words of length $k$. In the notation of the question this is $F(k+1)$. The final theorem uses `Seaweed.indexOnePairs n` at the original index $n$. Only positive sizes are relevant.

## Additional numerical checks

The formal result proves $\lambda>1.74$. A separate outward-rounded integer computation gives

$$
1.748648520 < \lambda < 1.7486485248.
$$

The refined bounds do not enter the Lean proof. The method and its rigorous treatment of omitted states and rounding are in [Fold.md](numerics/Fold.md). Use Python 3 and a C++17 compiler with unsigned 128-bit integer support, such as GCC on x86-64. The large calculation retains 1,492,611 states. Keep assertions enabled.

```sh
cd numerics
python3 coarse.py
g++ -O3 -std=c++17 Fold.cpp -o fold && ./fold
```

- `coarse.py` independently proves $1.74<\lambda<1.76$ by prefix and suffix enumeration with exact rational bounds (about 25 s).
- `Fold.cpp` checks the eight-decimal enclosure (about 25 s, 0.7 GB).


For a small calculation after the build, use the following in a Lean file.

```lean
import IndexOne
open Seaweed

#check Family.canonical
#check Standard.Line.canonical
#check Standard.Line.parabolic_orbit
#check Standard.Line.matrix_index
#check Standard.Line.asymptotics
#check Family.Split.canonical
#check Standard.remainingData
#check Standard.tyj
#check Standard.matrix_index
#check Standard.canonical
#print axioms Standard.canonical
#eval (List.range 9).map fun r =>
  (r, Exec.total .A r, Exec.total .B r, Exec.total .C r, Exec.total .D r)
```

The final tuple should be `(8, 586, 512, 512, 584)`. This reference procedure checks all $4^r$ ordered pairs.
