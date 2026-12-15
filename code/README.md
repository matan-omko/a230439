# Computing F(n)

$F(n)$ counts the ordered pairs of compositions of $n$ whose meander graph is a single path ([OEIS A230439](https://oeis.org/A230439); see the [top-level README](../README.md)). This directory holds the solver behind [`data/values.csv`](../data/values.csv) for $n \le 144$, the saved modular residues, and the Python scripts that turn residues into exact integers. Run every command from `code/`.

The values are numerical results. They are not inputs to the proof.

## Algorithm

`solver.cpp` computes $F(1),\dots,F(N)$ modulo one prime $p < 2^{24}$, fixed at compile time.

Let $A(d,o)$ be the sum of all words (compositions) with part sum at most $d$ and $o$ odd parts. At budget $N$, start from the symmetric tensor

    A(N,0) ⊗ A(N,2) + A(N,2) ⊗ A(N,0) + A(N,1) ⊗ A(N,1).

A path has exactly two fixed points among the two involutions, so exactly two odd parts in total. Every step reduces both sums equally, so unequal sums never reach a terminal. At layer $d$ the coefficient of $(1)\otimes(1)$ is $F(N-d+1)$, and every other pair with equal heads dies. For unequal heads $q<y$, move to layer $d-q$: delete $q$ and replace $y$ by $(a,b)$, omitting $b=0$, where

    k = y - q,   b = q mod k,   a = k - b.

This preserves the number of odd parts. Even $n$ only uses the first two summands and odd $n$ only the third, so the two parities run as separate passes (`PARITY=0` or `1`) at about half the memory each.

The state is stored in compressed form. For each budget $d$ and odd count $o$, $B[d,o]$ is a growing echelon basis of suffix distributions, each row written by first letter plus the id of a suffix row in a smaller budget. Row 0 is $A(d,o)$. The tensor is $E + E^{T}$ with

    E = sum over o, i of B[d,o][i] ⊗ E[d,o][i].

To produce layer $d$, take every pair of source rows at $d+q$ in both orientations. The $q$-slice of one row is already in $B[d,o]$ coordinates; multiply it by the $y$-slice of the opposite row and sum over all $(q,y)$ giving the same $a$. If $b=0$ the right suffix already lies in $B[d-a,t]$ with $t=2-o-(a \bmod 2)$. If $b>0$, prefixing $b$ gives raw first-letter coordinates, which are reduced against the existing pivots; independent remainders become new rows. Old rows are never rewritten, and every insertion goes to a strictly smaller budget than the tensor being assembled, so jobs with different $(a,o)$ run in parallel without conflicts. Once layer $d$ is scored, heads that can no longer be used are freed. No interpolation or oracle is involved, and pivots may differ between primes, so CRT needs no rank assumption.

### Implementation

The current solver keeps the recurrence and echelon order above and changes only storage and kernels:

- Rows are stored in pages. A page header gives the head and a range of 256 suffix ids; each entry takes one byte for the offset and three for the residue.
- Slices are grouped by their last possible use (the smaller of the head and the opposite row's largest head), so a group is freed as soon as it is dead and surviving tails are never recopied.
- Each 32-row task updates 16 rows at a time with four AVX2 vectors (four 64-bit lanes of 32-bit products), with accumulators reduced periodically under a count of multiply-adds per coordinate.
- Deferred pivot updates are applied in descending 256-column strips, so the active accumulator stays within 32 KiB. Workers reuse scratch storage and skip inactive pivots.

At N = 150 (even, same prime, same CPU share) this gives identical residues and work counts with 38% less wall time and 36% less memory than the previous version. jemalloc (`LD_PRELOAD`) is optional; `launch.sh` uses it when installed.

## Building and running

C++17, OpenMP and an AVX2 CPU are required.

```sh
g++ -O3 -march=native -fopenmp -DPRIME=16777213 solver.cpp -o solver
PARITY=0 ./solver 144 > even.txt     # lines "n F(n) mod p"; odd n are printed as 0
PARITY=1 ./solver 144 > odd.txt      # odd n only
```

Without `PARITY` both parities run in one pass. `run.sh N PRIME PARITY` compiles the solver for that prime, writes `crt/N.PRIME.pPARITY`, checks it against `../data/values.csv` modulo the prime, and merges both parities into `crt/N.PRIME` once both exist. For example, `./run.sh 60 16777213 0 && ./run.sh 60 16777213 1` takes a few seconds and checks $n \le 60$.

Measured on a shared 24-core laptop (24 threads requested, other jobs running), for one prime and one parity:

| N | parity | wall time | peak memory |
|---|---|---|---|
| 150 | even | 110 s | 3.2 GB |
| 150 | odd | 121 s | 2.9 GB |
| 160 | even | 233 s | 4.8 GB |
| 160 | odd | 204 s | 4.6 GB |

## From residues to exact values

The saved residues are in `crt/` (file `N.p` lists $F(n) \bmod p$ for $n \le N$). Reproducing the table from them takes well under a second:

```sh
python3 cert.py 140 crt 12    # direct CRT over the six 140.* tables -> crt/F140.txt
python3 lift.py 144           # renewal lift 141..144 from five residues -> crt/F144.txt
python3 verify.py 144         # all cross-checks below
python3 lift.py check         # rerun the lift from 120 and compare with the direct CRT through 140
```

- `cert.py` combines the residues modulo 2097097, 2097131, 2097133, 2097143, 16777199 and 16777213 and checks that their product exceeds the upper bound in `tables/short12.tsv` (pairs with no proper common cut and two odd blocks, from `bound.cpp`). So the CRT value through 140 is the unique candidate below the bound.
- `lift.py` gets 141 to 144 from fewer bits. The first-joint renewal formula, with integer upper bounds on the irreducible series, places each $F(n)$ in an interval whose width is known before the run; five 24-bit primes exceed the largest width. The argument is in [renewal.md](renewal.md).
- `verify.py` checks the result against `../data/values.csv`, against every residue file in `crt/` (including 1000003 through 132 and the 150-term table for 16777213), and against renewal enclosures anchored at 120 for four cutoffs.

The small inputs in `tables/` can be regenerated:

```sh
g++ -O3 bound.cpp -o bound && ./bound 12 200 > tables/short12.tsv
g++ -O3 -march=native jstrong.cpp -o jstrong && ./jstrong 22 200 > tables/strong22.tsv
g++ -O3 -march=native em.cpp -o em && ./em 22 200 > tables/em22.tsv
for p in 16777213 16777199 16777183; do
  g++ -O3 -march=native -fopenmp -DPRIME=$p endpoint.cpp -o endpoint && ./endpoint 65 > tables/end.$p
done
python3 renew.py              # exact M_1..M_64 from the endpoint tables, enclosure widths
```

`bound.cpp`, `jstrong.cpp` and `em.cpp` share the checked integer type in `uint.inc`, which aborts on overflow.

### Upper bounds

The bound counters sweep completed blocks in endpoint order. They hold the matching of open ends in the exposed interval, whose length is the difference between the two completed sums. A same-side step appends a block; a crossing step joins the exposed matching against a rainbow and rejects internal cycles. Once the exposed length exceeds the cutoff L, the matching is forgotten and only length parity and odd-block count are kept. Forgetting connections never rejects an acyclic graph, so every genuine pair is counted and the result is an upper bound.

## Status toward n = 200

The renewal lift reconstructs $F(141),\dots,F(200)$ from six 24-bit primes (16777213, 16777199, 16777183, 16777153, 16777141, 16777139): the largest enclosure width at N = 200 is about 143.6 bits and the six-prime product is about 144 bits. Each prime is run as two parity passes at N = 200. Extrapolating the measured work and throughput, the 12 passes are projected at about 9 to 11 hours in total with a peak of 30 to 35 GB. This has not been run yet; $F(200)$ has not been computed.

To launch (from `code/`):

```sh
python3 certify.py test   # self-test: enclosure widths per N, and the 144 lift from saved residues
./launch.sh 200           # 12 sequential passes into results/, then certify.py 200 results
```

`launch.sh` builds one binary per prime, runs even then odd for each prime, checks every half against `../data/values.csv` and the saved residues (`certify.py check`), and stores a checksum. Rerunning the same command resumes: checked halves are skipped and an interrupted half restarts. Each invocation stops after 12 hours by default (`./launch.sh 200 HOURS` to change it). `WRAP="..."` prefixes every build and solver command with a resource limiter, and `THREADS` sets the OpenMP thread count. The last step, `python3 certify.py 200 results`, merges the parities, applies the renewal certificate from the exact 140-term seed, cross-checks against `crt/F144.txt` and `crt/150.16777213`, and writes `results/F200.txt`. `results/` is not tracked.

## Credits

OpenAI ChatGPT/Codex and Anthropic Claude assisted with the algorithm, code and computations.
