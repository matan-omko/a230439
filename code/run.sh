#!/bin/bash
# Usage: ./run.sh N PRIME PARITY  -> crt/N.PRIME.pPARITY, merged into crt/N.PRIME once both parities exist.
set -euo pipefail
cd "$(dirname "$0")"
n=$1; p=$2
export PARITY=$3
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-$(nproc)} MALLOC_ARENA_MAX=${MALLOC_ARENA_MAX:-8}
mkdir -p build crt
exe=build/solver-$p
if [[ ! -x $exe || solver.cpp -nt $exe ]]; then g++ -O3 -march=native -fopenmp -DPRIME="$p" solver.cpp -o "$exe"; fi
base=crt/$n.$p.p$PARITY
/usr/bin/time -f 'wall %e s, peak RSS %M KiB' "$exe" "$n" >"$base.tmp" 2>"$base.log"
test "$(wc -l <"$base.tmp")" = "$n"
python3 combine.py "$n" "$p" "$PARITY" | tee -a "$base.log"
