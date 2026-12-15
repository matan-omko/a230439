# Exact computation of F(n)

```sh
python3 a230439.py N [--direct] [--gpu] > F.csv     # exact F(1..N), 1 <= N <= 200, CSV "n,F"
```

Needs g++ (C++17, OpenMP), an AVX2 CPU and Python 3.8+. `solver.cpp` computes $F(1..N) \bmod p$ for one prime $p<2^{24}$ fixed at compile time and one parity of $n$ (env `PARITY=0|1`; the two halves need about half the memory each). `a230439.py` compiles it per prime, runs the passes it needs, and combines them exactly. Binaries, bound tables and residues are cached in `cache/` (gitignored); an interrupted run resumes at the last finished pass, and a pass at budget $N$ serves every smaller $N$. Delete `cache/` after editing the sources.

Measured on a shared 24-core laptop, one prime and one parity: N = 150 takes about 2 min and 3 GB, N = 160 about 4 min and 5 GB. Work grows roughly like $N^{12}$; N = 200 is projected at 45 min and 30–35 GB per pass, about 9–11 h for the 12 passes. jemalloc is preloaded when installed.

**GPU.** `--gpu` compiles `solver.cpp -DGPU` with the CUDA kernels in `gpu.cu` (round 6; CUDA 13.1, `nvcc -arch=native`; about 10 GB of free VRAM). Jobs above $6.5\cdot10^5$ estimated updates go to the GPU, which caches whole input columns (7 GiB), joins them by row, builds its own product lists and batches up to 16 jobs per submission; CPU workers run the small jobs and consume packed GPU results while the device runs, inserting new pivots with AVX2. Above N = 180 an output that overflows the residual buffer is detected before more work is staged and its row range is halved and resubmitted (`TEST_RESIDUAL_LIMIT=k` forces this path for testing). Residues are identical, so CPU and GPU passes share `cache/`. With 4 threads (the `--gpu` default) on an RTX 5070 Ti Laptop GPU, round 6 is about 3.5× faster than round 5: an N = 150 pass takes about 21 s using about 1.3 CPUs, and all 12 passes at N = 200 are projected at 1.4–1.7 h on a quiet machine.

## Exact reconstruction

- **Direct** ($N\le144$, or `--direct`): CRT over the $k$ largest 24-bit primes, with $k$ minimal such that their product exceeds an upper bound on $F(n)$ for all $n\le N$: the number of pairs with disjoint proper cuts and two odd blocks (7 primes at 144, 9 at 200). Each result is the unique residue class representative in $(0,\text{bound}]$.
- **Renewal** ($144<N\le200$): $F(1..144)$ from `../data/values.csv` seed an integer interval for each later $F(n)$, so fewer primes are needed (5 at 160, 6 at 200). The interval widths do not depend on the unknown values, so the prime count is fixed before any pass; afterwards every $F(n)$ is checked to lie in its interval, and the seed is checked against every residue.

### The renewal interval

Splitting a path at its first joint gives, with $X(z)=\sum_{k\ge0}F_{k+1}z^k$ and the joint-free series $G,E,M$ of the proof (page 2), $X = G + 2E^2 + M(X-G)$. Multiply by $1-qz$ with $q = F_s/F_{s-1}$ ($s=144$) and take the coefficient of $z^{h}$, $h=n-1$:

$$F_n = qF_{n-1} + G_h - qG_{h-1} + 2\big((E^2)_h - q(E^2)_{h-1}\big) + \sum_{i=1}^{h} M_i\big(F_{n-i} - qF_{n-i-1} - G_{h-i} + qG_{h-i-1}\big).$$

$G$ and $E$ are bounded between 0 and integer upper bounds; $M_i$ is exact for $i\le64$ and bounded by $[0, \overline M_i]$ beyond, taking both signs of its multiplier into account. For $n\le200$, a term with an uncertain multiplier only involves $F_j$ with $j\le s$, so the unknown values only translate the interval. All arithmetic is exact integer arithmetic; the answer is $a+((r-a) \bmod P)$ for the interval $[a,b]$ and CRT residue $r$ mod $P$, checked against $b$.

- **Exact $M_1..M_{64}$**: `solver N endpoint` counts gap words from row A to any cut, $D = M + MD$; three primes, checked against the disjoint-cut bound.
- **Upper bounds** (`bounds.cpp`, window $L=22$): sweep completed blocks in endpoint order, holding the matching of open ends in the exposed interval. A same-side step appends a block; a crossing step joins the exposed matching against a rainbow and rejects internal cycles. Past exposure $L$ the matching is forgotten and only parity and odd-block count are kept. Forgetting connections never rejects an acyclic graph, so every genuine pair is counted. Mode `g` bounds $G$; mode `em` requires an initial cut and bounds $E$ and $M$ (both initial sides counted, so halved). The tables take about 30 s and are cached.

## Solver

Let $A(d,o)$ be the sum of all compositions with part sum at most $d$ and $o$ odd parts. At budget $N$ start from the symmetric tensor $A(N,0)\otimes A(N,2) + A(N,2)\otimes A(N,0) + A(N,1)\otimes A(N,1)$: a path has exactly two fixed points, i.e. two odd parts in total. At layer $d$ the coefficient of $(1)\otimes(1)$ is $F(N-d+1)$, and every other pair with equal heads dies. For unequal heads $q<y$, move to layer $d-q$: delete $q$ and replace $y$ by $(a,b)$, omitting $b=0$, where $k=y-q$, $b=q \bmod k$, $a=k-b$. Even $n$ use only the first two summands, odd $n$ only the third.

For each budget $d$ and odd count $o$, $B[d,o]$ is a growing echelon basis of suffix distributions, each row written by first letter plus the id of a suffix row at a smaller budget; row 0 is $A(d,o)$. The tensor is $E+E^T$ with $E=\sum_{o,i} B[d,o][i]\otimes E[d,o][i]$. A layer is assembled from all pairs of source rows; new suffixes are reduced against existing pivots and independent remainders become new rows. Old rows are never rewritten and every insertion goes to a strictly smaller budget, so jobs with different $(a,o)$ run in parallel. Pivots may differ between primes; CRT needs no rank assumption.

Storage and kernels: rows are stored in pages of up to 256 suffix ids (one byte offset, three bytes residue); slices are grouped by last possible use and freed as soon as they die; each 32-row task updates 16 rows at a time with four AVX2 vectors; deferred pivot updates are applied in descending 256-column strips so the accumulator stays within 32 KiB.
