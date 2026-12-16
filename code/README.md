# Exact counts

```sh
python3 code/a230439.py --type A 200    # also B, C, D; prints CSV r,F up to N <= 200
python3 code/a230439.py --test          # rebuilds the kernels, checks every type through rank 32
python3 code/a230439.py 60 | diff - <(head -61 data/values.csv)   # type A, header n,F
```

A is indexed by composition size $n$ (Lie type $A_{n-1}$); B and C start at rank 1, D at rank 2.
Counts are ordered pairs of simple-root subsets for fixed Bourbaki roots.

Requirements: Python 3.8+, g++ with C++17 and OpenMP, an AVX2 CPU. `--gpu` adds a CUDA path
(nvcc, at least 10 GiB free VRAM). The driver preloads jemalloc if installed and honours
`OMP_NUM_THREADS`.

| File | Role |
|---|---|
| `solver.cpp` | Modular dynamic program over residual pairs (Panyushev's reduction), incremental echelon bases per budget and grade; `-DFOREST` builds the B/C/D specialization |
| `gpu.cu` | Optional CUDA kernels for the same jobs |
| `bounds.cpp` | Majorants for the joint-free coefficients, used by the renewal-interval certificate |
| `a230439.py` | Driver: builds kernels, runs one pass per 24-bit prime, CRT, interval certificates |

One set of forest passes serves B, C and D: $F_B=F_C=K_e+K_o$ and
$F_D(r)=2K_e(r)-K_o(r-1)+2H(r)+[2\mid r]\,2F_A(r/2)$. The number of primes per value is fixed in
advance by a proved interval (direct prefix/tail bounds through 64, then the renewal of the paper,
section 05). The method and its validation are in section 07 of the paper.

Completed passes are cached in `code/cache/` and resumed on rerun; clear it after changing the
algorithm. Setting `FOREST_SCRATCH` to a local directory lets large B/C/D allocations use unnamed
files. Rank 200 in type A needs 30–40 GiB of host memory; B/C/D need substantially more and are
tabulated here only to rank 80.
