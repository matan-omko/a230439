"""Exact F(1..N) for OEIS A230439, 1 <= N <= 200, printed as CSV "n,F" to stdout.

    python3 a230439.py N [--direct] [--gpu]

Each pass runs solver.cpp for one 24-bit prime and one parity of n; the residues are
combined by CRT. With n <= 144 (or --direct) the result is the unique solution below an
upper bound on F. Beyond the table, F(1..144) from data/values.csv seed the renewal
interval of README.md, which needs fewer primes (6 instead of 9 at N = 200). Binaries,
tables and residues are cached in code/cache/, so an interrupted run resumes by pass.
--gpu builds solver.cpp with the CUDA kernels of gpu.cu (needs nvcc) for the large jobs.
OMP_NUM_THREADS sets the threads (4 by default with --gpu); jemalloc is preloaded when installed.
"""
import csv, os, shutil, subprocess, sys
from collections import defaultdict
from math import isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
CACHE = HERE / 'cache'
SEED = HERE.parent / 'data' / 'values.csv'
L, K = 22, 64      # bound window; exact M_i for i <= K from endpoint counts
JEMALLOC = '/usr/lib/x86_64-linux-gnu/libjemalloc.so.2'
GPU = '--gpu' in sys.argv


def log(*a):
    print(*a, file=sys.stderr, flush=True)


def primes(k):
    """The k largest primes below 2^24."""
    out, x = [], (1 << 24) - 1
    while len(out) < k:
        if all(x % d for d in range(3, isqrt(x) + 1, 2)):
            out.append(x)
        x -= 2
    return out


def build(name, srcs, *flags, cc=('g++', '-march=native')):
    exe = CACHE / name
    if not exe.exists() or exe.stat().st_mtime < max((HERE / s).stat().st_mtime for s in srcs):
        log('compiling', name)
        subprocess.run([*cc, '-O3', '-std=c++17', *flags, str(HERE / srcs[0]), '-o', str(exe)],
                       check=True)
    return exe


def solver(p):
    if not GPU:
        return build(f'solver-{p}', ['solver.cpp'], '-fopenmp', f'-DPRIME={p}')
    nvcc = shutil.which('nvcc') or '/usr/local/cuda/bin/nvcc'
    lib = Path(nvcc).resolve().parent.parent / 'lib64'
    obj = build(f'gpu-{p}.o', ['gpu.cu'], '-c', f'-DPRIME={p}', cc=(nvcc, '-arch=native'))
    return build(f'solver-gpu-{p}', ['solver.cpp', 'gpu.cu'], '-fopenmp', f'-DPRIME={p}', '-DGPU',
                 str(obj), f'-L{lib}', f'-Wl,-rpath,{lib}', '-lcudart')


def run(name, cmd, n, env=None):
    """Cached output of cmd: n lines "i v...", as a list of int rows (row 0 = None)."""
    out = CACHE / name
    if not out.exists():
        log('running', name)
        tmp = Path(f'{out}.tmp')
        with open(tmp, 'w') as f, open(f'{out}.log', 'w') as e:
            subprocess.run(cmd, stdout=f, stderr=e, check=True, env=env)
        tmp.replace(out)
    rows = [None] + [list(map(int, l.split())) for l in out.read_text().splitlines()]
    assert len(rows) > n and all(rows[i][0] == i for i in range(1, n + 1)), out
    rows = [None] + [r[1:] for r in rows[1:]]
    return rows[:n + 1]


def residues(N, p):
    """F(1..N) mod p; both parities as separate passes (half the memory each)."""
    exe = solver(p)
    env = dict(os.environ)
    if os.path.exists(JEMALLOC) and 'LD_PRELOAD' not in env:
        env.update(LD_PRELOAD=JEMALLOC, MALLOC_CONF='dirty_decay_ms:300,muzzy_decay_ms:0')
    if GPU:  # the host thread driving the GPU should not compete with spinning workers
        env.setdefault('OMP_WAIT_POLICY', 'PASSIVE')
        env.setdefault('OMP_NUM_THREADS', '4')
    r = [0] * (N + 1)
    for a in (0, 1):
        # A pass at budget N' >= N gives the same residues for n <= N.
        done = [int(f.name.split('.')[0]) for f in CACHE.glob(f'*.{p}.p{a}')]
        M = min([m for m in done if m >= N], default=N)
        env['PARITY'] = str(a)
        rows = run(f'{M}.{p}.p{a}', [str(exe), str(M)], N, env)
        for n in range(1, N + 1):
            assert rows[n][0] == 0 or n % 2 == a
            r[n] += rows[n][0]
    return r


def crt(N, ps):
    z, m = [0] * (N + 1), 1
    for p in ps:
        r, u = residues(N, p), pow(m, -1, p)
        z = [x + m * ((y - x) * u % p) for x, y in zip(z, r)]
        m *= p
    return z, m


def disjoint_bound(N):
    """Pairs with disjoint proper cuts and two odd blocks; an upper bound on F."""
    w, ans = {(0, 0): 1}, [0]
    for i in range(1, N + 1):
        z, s = defaultdict(int), 0
        for (a, b), c in w.items():
            x, y = a + ((a ^ i) & 1), b + ((b ^ i) & 1)
            s += c * (x + y == 2)
            z[a, b] += c
            if x + b <= 2: z[x, b] += c
            if a + y <= 2: z[a, y] += c
        ans.append(s)
        w = z
    return ans


def direct(N):
    bd = disjoint_bound(N)
    k = next(k for k in range(1, 20) if prod(primes(k)) > max(bd))
    z, m = crt(N, primes(k))
    assert all(0 < z[n] <= bd[n] and (n == 1 or z[n] % 2 == 0) for n in range(1, N + 1))
    return z


def conv(a, b, n):
    return sum(a[i] * b[n - i] for i in range(n + 1))


def renewal_tables():
    """Integer upper bounds G, E, M on joint-free pieces (index = gap count), with exact M_1..M_K."""
    exe = build('bounds', ['bounds.cpp'])
    g = [r[0] for r in run(f'g{L}', [str(exe), str(L), '200', 'g'], 200)[1:]]
    em = run(f'em{L}', [str(exe), str(L), '200', 'em'], 200)[1:]
    e, m = [r[0] // 2 for r in em], [r[1] // 2 for r in em]
    assert all(0 <= m[i] <= e[i] <= g[i] for i in range(200))
    # Endpoint counts D_k (words from A to any cut) satisfy D = M + M*D.
    ps, d, q = primes(3), [0] * (K + 1), 1
    for p in ps:
        exe = solver(p)
        z, u = run(f'end{K + 1}.{p}', [str(exe), str(K + 1), 'endpoint'], K + 1), pow(q, -1, p)
        for k in range(1, K + 1):
            d[k] += q * ((z[k + 1][0] - d[k]) * u % p)
        q *= p
    h = disjoint_bound(K + 1)
    assert q > max(h) and all(0 <= d[k] <= h[k + 1] for k in range(K + 1))
    M = [0] * (K + 1)
    for k in range(1, K + 1):
        M[k] = d[k] - conv(M, d, k)
    assert M[:17] == [0, 1, 0, 0, 1, 0, 3, 0, 4, 2, 13, 4, 14, 14, 49, 30, 73]
    for i in range(K + 1):
        assert 0 <= M[i] <= m[i] and (i >= L or m[i] == M[i])
        m[i] = M[i]
    return g, e, m


def interval(data, F, n, s):
    """Integer interval containing F(n), from F(1..n-1) and the bounds; anchor q = F(s)/F(s-1)."""
    G, E, M = data
    a, b, h = F[s], F[s - 1], n - 1
    lo = hi = a * F[n - 1]
    lo -= a * (G[h - 1] + 2 * conv(E, E, h - 1))
    hi += b * (G[h] + 2 * conv(E, E, h))
    for i in range(1, h + 1):
        j = n - i
        assert i <= K or j <= s
        delta = b * F[j] - a * F[j - 1]
        lower, upper = delta - b * G[j - 1], delta + (a * G[j - 2] if j >= 2 else 0)
        if i <= K:
            lo += M[i] * lower; hi += M[i] * upper
        else:
            lo += M[i] * min(0, lower); hi += M[i] * max(0, upper)
    return -(-lo // b), hi // b


def renewal(N, seed):
    s = len(seed) - 1
    assert s < N <= min(200, s + K)
    data = renewal_tables()
    # Zeros in place of unknown F(n > s) shift both ends equally (all their multipliers are
    # exact), so the widths are known before any pass; +1 allows for rounding.
    f0 = seed + [0] * (N - s)
    width = max(b - a + 2 for a, b in (interval(data, f0, n, s) for n in range(s + 1, N + 1)))
    k = next(k for k in range(1, 20) if prod(primes(k)) > width)
    log(f'renewal from {s}: max width {width.bit_length()} bits, {k} primes')
    z, m = crt(N, primes(k))
    for p in primes(k):
        assert all(x % p == y % p for x, y in zip(seed, residues(N, p)))
    f = list(seed)
    for n in range(s + 1, N + 1):
        a, b = interval(data, f, n, s)
        c = a + (z[n] - a) % m
        assert c <= b and b - a + 1 <= width and c > 0 and c % 2 == 0
        f.append(c)
    return f


def main():
    args = [a for a in sys.argv[1:] if a not in ('--direct', '--gpu')]
    if len(args) != 1 or not args[0].isdigit() or not 1 <= int(args[0]) <= 200:
        sys.exit(__doc__)
    N = int(args[0])
    CACHE.mkdir(exist_ok=True)
    with open(SEED, newline='') as fh:
        seed = [0] + [int(r['F']) for r in csv.DictReader(fh)][:144]  # renewal seed: n <= 144
    f = direct(N) if '--direct' in sys.argv or N < len(seed) else renewal(N, seed)
    print('n,F')
    for n in range(1, N + 1):
        print(f'{n},{f[n]}')


if __name__ == '__main__':
    main()
