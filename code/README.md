# Exact Frobenius seaweed counts

From the repository root, run

```sh
python3 code/a230439.py --type A 60
python3 code/a230439.py --type B 60
python3 code/a230439.py --type C 60
python3 code/a230439.py --type D 60
python3 code/a230439.py --test
```

Each typed invocation prints CSV `r,F` through the requested size, at most 200.
A uses composition size $r$ (Lie type $A_{r-1}$). B and C start at rank 1,
D at rank 2. Counts are ordered standard pairs for fixed Bourbaki roots.
Omitting `--type` preserves A's `n,F` header and the original Pages check
`python3 code/a230439.py 60 | diff - <(head -61 data/values.csv)`.
The new `--test` uses a temporary cache and checks every type through 32 against
the CSVs and the independent small-rank counts. It builds both kernels from scratch.

Use Python 3.8+, g++ with C++17 and OpenMP, and an AVX2 CPU. The driver
preloads jemalloc when installed. `--gpu` adds nvcc, CUDA and a compatible
GPU. Allow at least 10 GiB free VRAM. The GPU default is four host threads.
Set `OMP_NUM_THREADS` to override the thread count.

Each completed modular pass is published atomically in `code/cache/`.
Rerun the command to resume. Larger budgets serve smaller ones. CPU and GPU
residues are interchangeable. B, C and D reuse all forest passes. The driver
also caches binaries and certificate tables. Clear the cache after changing
the algorithm or encoding. Rank 200 can require tens of GiB of host memory
for A and substantially more for forests, including with CUDA.

For B/C/D, setting `FOREST_SCRATCH` to a writable directory enables
file-backed storage for allocations of at least 32 KiB in packed rows,
lifetime slabs and split CUDA results. Use a local Linux filesystem supporting
`O_TMPFILE` and `posix_fallocate`. The OS can reclaim those pages under
memory pressure. Files are unnamed and disappear on release or exit. Only
completed prime passes survive a restart. The log reports peak mapped KiB
separately from RSS, which includes resident file pages. At 110 one prime
used 935 MiB of scratch. Allow for very steep growth and check disk space
before increasing the budget.

## One reduction, two boundaries

At remaining budget $d$, each space $B[d,o]$ is an incremental echelon
basis of suffix distributions by grade. Entries store the head and a
smaller-budget suffix id, with a separate empty word. The tensor is stored
as $E+E^T$, where each basis row has a partner distribution in $E$.
For unequal heads $q<y$, subtract $q$ from both weights, delete $q$ and
replace $y$ by $(y-q-b,b)$ with $b=q\bmod(y-q)$, dropping a zero part.
Thus the consumed weight is $N-d$. This contraction preserves the tail.

The template policy supplies `total`, `grade(head)`, `seed()` and `score(d)`.
A job with new head $a$ and opposite grade $o$ owns destination
$B[d-a,\mathrm{total}-o-\mathrm{grade}(a)]$. Jobs write distinct spaces,
rows are immutable after insertion, and terminal scoring precedes release.

* **Paths** grades by odd parts, with total 2. Start with all suffixes of
  weight at most $N$ in grades $0+2$ or $1+1$. These give the even and odd
  passes. Only the exact pair $((1),(1))$ scores at rank $N-d+1$.
  Endpoint mode changes the seeds to count paths with prescribed end cuts.
* **Forests** uses one grade and all compositions including the empty word.
  Equal heads die. Score an empty row against $1^k$ for $K_e,K_o$ by
  positive deficit parity and against $1^*(2|3)$ for $H$ at odd $k\ge3$.
  The latter permits one free final vertex. Each scores at $N-d+k$.
  Retain an empty row's partner until scoring even though it cannot
  reduce further. The driver builds this specialization with `-DFOREST`.
  Before inserting pivots, it
  discards a whole partner with head $a$ if the first and last keys of the
  sorted basis row both have head $a$. Every product then has equal heads.
  The empty word has key zero, so this cannot delete a terminal. Processing
  shorter residual rows first limits fill during elimination. Coefficients
  still go to the original partner indices.

Forest scoring starts a tail when the first factor is empty. Removing
one leading singleton decreases both $d$ and $k$ by one, preserving
$N-d+k$. Thus two tails that reach the same suffix id in the same layer
can be added if their consumed lengths have the same parity. Each step
flips that parity. An empty suffix after the step scores a pinned tail.
A final 2 requires an odd prefix and a final 3 an even prefix. Both give
an odd deficit of at least three. These free-last contributions arrive
before their output rank is emitted. Only two residues per suffix id
need to pass between successive layers.

B and C have identical indices under the omitted-root correspondence of
[Panyushev and Yakimova](https://arxiv.org/abs/1601.00305). Each path of a
valid forest contains exactly one pin in the short row's missing tail.
For D, even deficits pin the entire tail, odd deficits leave its last vertex
free. The two full-row signs coincide on a final singleton. Removing this
singleton gives the subtraction below. Two full rows give an alternating
cycle with opposite signs, counted by halving every part. The ordered totals are

$$F_B=F_C=K_e+K_o,\qquad
F_D(r)=2K_e(r)-K_o(r-1)+2H(r)+[2\mid r]2F_A(r/2).$$

D uses the published exact A table through 100 for the crossing term.

All types share 24-bit modular arithmetic, 256-id pages, lifetime slabs,
AVX2 updates and pivot insertion. CUDA receives the same job layout,
joins page ranges by row, applies products and old pivots, and returns
packed coefficients and residuals. Large outputs can be split by row.
Unrepresentable device jobs fall back to the CPU. Forest budgets through
120 use a 3.75 GiB device page cache and four 96 MiB pinned transfer buffers
(`-DSMALL_FOREST` on both host and device). Larger forests and A use
a 7 GiB device page cache, about 9.55 GiB total device allocations before
context overhead, and 1.5 GiB of pinned host buffers. No invariant requires
identical pivots across primes.

## Exact reconstruction

The driver reconstructs **one orientation** of each forest channel by
dividing the ordered residues by two modulo each odd prime. It combines
residues incrementally. At rank $n$ it adds primes until the product $P$
exceeds the integer interval width $u-l$, rechecking earlier coefficients
against every new prime. The unique candidate $l+((x-l)\bmod P)$ must be
at most $u$. Counts through 80 are checked against the CSVs when available.

### Direct prefix and tail bounds

The first 64 coefficients are recomputed directly from the same passes
(three primes at 64). `--direct` extends this method to all ranks, using
nine primes at 200. A counts disjoint proper cuts with two odd parts.
For forests let $m=n-k$ be the short endpoint. Record the cuts through
$m$, including that endpoint. Fix the first colour by row swap, taking
one empty prefix when $m=0$. The last cut determines the short row.

After a cut the endpoint difference $d$ has the parity of the number $h$
of completed odd blocks. Each odd centre needs a separate exposed end
or it would already be stranded without a pin. Thus $h\le d$.
A same-colour step of length $x$ adds $x\bmod2$ odds. A switch adds
$(h+x)\bmod2$ and requires $x\ge h$. These rules give the direct prefix bound.

Let $m+j$ be the first full cut beyond $m$. For fully pinned tails all
subsequent parts are singletons. Counting the $k$ odd parts forces
$j=h$ or $h+1$, with $1\le j\le k$. For $H$ there are $k-2$ odd parts
and $h\le k-2$. Either $j=k$ with $k=h+2$ or $h+3$, or the subsequent
parts are ones ending in 2 or 3, with $j=h$ or $h+1$. There are at most
four endings. When $k=h+2$ or $h+3$, the final part must fit in $k-j$,
leaving at most three subsequent-part possibilities plus $j=k$.

### Renewal bounds

Write $F=J+T/(1-M)$, indexing $F,J$ by rank and $E,M$ by gap count.
For A, $J=zG$ and $T=2zE^2$ as in the paper. For each half-channel,
take the last adjacent opposite cuts **through $m$**. The prefix is an
A path ending in a cut, since all earlier vertices must reach the shared
vertex to reach a pin. Gluing it back preserves the deficit and all pins.
The joint-free remainder has positive short endpoint and prescribed first
colour. Thus $J$ counts joint-free forests up to row swap, and
$T=IE$ with $I$ counting these restricted remainders, $0\le I\le J$.
This split works separately for both parities and the free-last channel.

`bounds.cpp` sweeps completed blocks, rejecting switches of distance one
within the joint-free word. It splices exposed ends along each reversal,
rejecting cycles and, in forests, paths joining permanent ends. Beyond the
window (22 for A, 12 for forests) it forgets connections. Unknown ends
cannot cause a rejection. Exposure parity and the odd count survive.
When exposure equals the odd count in a forest, all ends are permanent.
Every genuine word survives. Apply the same tail bounds to these prefixes.
Checked 256-bit additions abort on overflow. The endpoint solver counts
$D=M+MD$ through 64 using three primes and the A direct bound, giving
exact $M_1,\ldots,M_{64}$ by triangular subtraction.

Take $a/b=F_{64}/F_{63}$ for A and $0/1$ for forests. With $\Delta_j=bF_j-aF_{j-1}$,

$$\Delta_n=b(J+T)_n-a(J+T)_{n-1}
 +\sum_{i=1}^{n-1}M_i(\Delta_{n-i}-bJ_{n-i}+aJ_{n-i-1}).$$

Every earlier $F$ is exact by induction. Bound unknown pieces between zero
and their majorants, allowing both signs of the multiplier for uncertain
$M_i$. No growth-rate estimate enters the proof. Replaying A's exact table
gives maximum width below $2^{143.64}$ (six primes).
For forests write $U=\bar J+\bar J\bar E$ and recursively majorize
$F$ by $R=U+\bar M R$, using the exact initial middle coefficients.
The width is at most the corresponding coefficient of
$U+\bar M\bar J+\bar M_{>64}R$. Its maximum through 200 is below
$2^{167.74}$, less than the product of seven primes. This bound is
independent of the unknown forest counts.
