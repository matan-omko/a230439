#!/bin/bash
# Usage: ./launch.sh N [HOURS]   (from anywhere; works in code/)
# Runs the 12 solver passes for N (even then odd for each of six 24-bit primes)
# sequentially into results/, then certifies F(141..N) with certify.py.
# Rerun the same command to resume: checked, checksummed halves are skipped and
# an interrupted half restarts. The whole invocation stops HOURS hours (default 12)
# after it starts, less one minute for cleanup.
# Optional: WRAP="cmd args --" prefixes every build/solver command (e.g. a resource
# limiter such as "systemd-run --user --scope -p MemoryMax=40G"); THREADS sets
# OMP_NUM_THREADS (default nproc). jemalloc is used if installed.
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR=$PWD/results
SECONDS=0
n=${1:?supply target N}
hours=${2:-12}
deadline=$((hours * 3600 - 60))
remaining() {
    local left=$((deadline - SECONDS))
    if ((left <= 0)); then
        echo "Time window exhausted. Completed files are safe; rerun to resume." >&2
        return 1
    fi
    echo "$left"
}
[[ $n =~ ^[0-9]+$ ]] && ((n >= 141 && n <= 200)) || { echo "N must be in 141..200" >&2; exit 2; }
read -r -a wrap <<<"${WRAP:-}"
mkdir -p results
exec 9>results/lock
flock -n 9 || { echo "Another launch holds the lock" >&2; exit 1; }
jemalloc=/usr/lib/x86_64-linux-gnu/libjemalloc.so.2
preload=()
[[ -r $jemalloc ]] && preload=(LD_PRELOAD=$jemalloc MALLOC_CONF=dirty_decay_ms:300,muzzy_decay_ms:0)
python3 -B certify.py test
for p in 16777213 16777199 16777183 16777153 16777141 16777139; do
    bin="results/solve-$p"
    for a in 0 1; do
        stem="results/$n.$p.p$a"
        if [[ -f "$stem.sha256" ]] && sha256sum -c --quiet "$stem.sha256" && python3 -B certify.py check "$stem" "$n" "$a" "$p"; then
            continue
        fi
        if [[ ! -x "$bin" || solver.cpp -nt "$bin" ]]; then
            limit=$(remaining)
            ((limit > 250)) && limit=250
            "${wrap[@]}" timeout -k 2 "$limit" g++ -march=native -O3 -std=c++17 -fopenmp -DPRIME="$p" solver.cpp -o "$bin.tmp"
            mv "$bin.tmp" "$bin"
        fi
        echo "$(date -Is) n=$n p=$p parity=$a"
        limit=$(remaining)
        "${wrap[@]}" timeout -k 2 "$limit" env PARITY="$a" OMP_NUM_THREADS="${THREADS:-$(nproc)}" OMP_WAIT_POLICY=PASSIVE "${preload[@]}" \
            /usr/bin/time -f 'wall %e RSS %M cpu %P sys %S' "$bin" "$n" verbose >"$stem.tmp" 2>"$stem.log"
        python3 -B certify.py check "$stem.tmp" "$n" "$a" "$p"
        mv "$stem.tmp" "$stem"
        sha256sum "$stem" >"$stem.sha256"
        tail -4 "$stem.log"
    done
done
python3 -B certify.py "$n" results
