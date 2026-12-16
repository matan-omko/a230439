# Exact counts

```sh
python3 code/a230439.py --type B 80     # A, B, C or D, CSV r,F through N <= 200
python3 code/a230439.py --test          # cold build, all types through 32
python3 code/a230439.py 60 | diff - <(head -61 data/values.csv)
```

Counts are ordered pairs for fixed Bourbaki roots. A uses composition size
$n$ (type $A_{n-1}$) and defaults to the header `n,F` when `--type` is omitted.
B and C start at rank 1, D at 2. The forest reference tables are
[`values-BC.csv`](../data/values-BC.csv) and [`values-D.csv`](../data/values-D.csv).

Use Python 3.8+, g++ with C++17 and OpenMP, and AVX2. The driver uses
jemalloc if installed and respects `OMP_NUM_THREADS`. For `--gpu` add nvcc
and a CUDA device with at least 10 GiB free.

Section 07 of the [paper](../paper/proof.typ) gives the reduction, fold
and certificates. In `solver.cpp`, A keeps a basis per budget and grade.
The `-DFOREST` build shares one power-series basis across ranks and scores
all three B/C/D channels together. For larger degrees `gpu.cu` expands
products on the device and returns only nonzero columns of each tile.
The host extends the pivots. The driver uses `bounds.cpp` and exact
prefixes to certify CRT reconstruction.

Completed prime passes in `code/cache/` resume on rerun. Clear the cache
after algorithm changes. Set `FOREST_SCRATCH` to a local Linux directory
supporting unnamed files to back the coefficient archive on disk.
Only completed passes survive exit. Rank 200 needs substantial host memory
even with CUDA and remains untested for forests.
