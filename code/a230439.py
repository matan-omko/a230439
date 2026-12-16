"""Exact ordered Frobenius seaweed counts through rank N (at most 200)."""
import argparse
import csv
import os
import shutil
import subprocess
import sys
import tempfile
from collections import defaultdict
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
CACHE = HERE / 'cache'
DATA = HERE.parent / 'data'
SEED = 64
FOREST_WINDOW = 12
L, K = 22, 64      # bound window; exact M_i for i <= K from endpoint counts
JEMALLOC = '/usr/lib/x86_64-linux-gnu/libjemalloc.so.2'
WARNINGS = ('-Wall', '-Wextra', '-Werror')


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


def build(name, srcs, *flags, cc=('g++', '-march=native', *WARNINGS)):
    exe = CACHE / name
    if not exe.exists() or exe.stat().st_mtime < max((HERE / s).stat().st_mtime for s in srcs):
        log('compiling', name)
        subprocess.run([*cc, '-O3', '-std=c++17', *flags, str(HERE / srcs[0]), '-o', str(exe)],
                       check=True)
    return exe


def solver(p, gpu, forest=False):
    flags = [f'-DPRIME={p}']
    if forest:
        flags.append('-DFOREST')
    tag = str(p) + ('-forest' if forest else '')
    sources = ['solver.cpp', 'gpu.cu'] if gpu or forest else ['solver.cpp']
    if not gpu:
        return build(f'solver-{tag}', sources, '-fopenmp', *flags)
    nvcc = shutil.which('nvcc') or '/usr/local/cuda/bin/nvcc'
    lib = Path(nvcc).resolve().parent.parent / 'lib64'
    obj = build(f'gpu-{tag}.o', ['gpu.cu'], '-c', *flags, cc=(
        nvcc, '-arch=native', '-Werror', 'all-warnings', '-Xcompiler=' + ','.join(WARNINGS)))
    return build(f'solver-gpu-{tag}', sources, '-fopenmp', *flags, '-DGPU',
                 str(obj), f'-L{lib}', f'-Wl,-rpath,{lib}', '-lcudart')


def run(name, command, n, env=None):
    """Build and run only on a cache miss. Publish completed passes atomically."""
    out = CACHE / name
    if not out.exists():
        log('running', name)
        cmd = command()
        tmp = Path(f'{out}.tmp')
        with open(tmp, 'w') as f, open(f'{out}.log', 'w') as e:
            subprocess.run(cmd, stdout=f, stderr=e, check=True, env=env)
        tmp.replace(out)
    rows = [None] + [list(map(int, l.split())) for l in out.read_text().splitlines()]
    if len(rows) <= n or any(rows[i][0] != i for i in range(1, n + 1)):
        raise ValueError(f'invalid cache file {out}')
    rows = [None] + [r[1:] for r in rows[1:]]
    return rows[:n + 1]


def residues(N, p, forest, gpu):
    """A larger budget serves all smaller ranks. Forests share all three columns."""
    env = dict(os.environ)
    env.pop('PARITY', None)
    if os.path.exists(JEMALLOC) and 'LD_PRELOAD' not in env:
        env.update(LD_PRELOAD=JEMALLOC, MALLOC_CONF='dirty_decay_ms:300,muzzy_decay_ms:0')
    if gpu:
        env.setdefault('OMP_WAIT_POLICY', 'PASSIVE')
        env.setdefault('OMP_NUM_THREADS', '4')

    def cached(mode, *args):
        suffix = f'.{p}.{mode}'
        budgets = (int(f.name.split('.')[0]) for f in CACHE.glob('*' + suffix))
        budget = min((m for m in budgets if m >= N), default=N)
        name = f'{budget}{suffix}'
        return run(name, lambda: [solver(p, gpu, forest), str(budget), *args],
                   N, env)[1:]

    if forest:
        return cached('forest', 'forest')
    rows = []
    for parity in (0, 1):
        env['PARITY'] = str(parity)
        part = cached(f'p{parity}')
        if any(row != [0] for n, row in enumerate(part, 1) if n % 2 != parity):
            raise ValueError(f'wrong parity modulo {p}')
        rows.append(part)
    return [[rows[n % 2][n - 1][0]] for n in range(1, N + 1)]


def combine(values, modulus, rows, p):
    """Extend every channel of a rectangular CRT table by one prime."""
    inverse = pow(modulus, -1, p)
    for channel, column in zip(values, zip(*rows)):
        for n, residue in enumerate(column, 1):
            channel[n] += modulus * ((residue - channel[n]) * inverse % p)
    return modulus * p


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


def unrestricted_prefixes(N):
    """Fix the first colour. The two endpoints differ by the odd count modulo 2."""
    counts = [[1]] + [[0] * (m + 1) for m in range(1, N + 1)]
    for m in range(1, N + 1):
        counts[m][m % 2] += 1
        for h, c in enumerate(counts[m]):
            if not c:
                continue
            for x in range(1, N - m + 1):
                counts[m + x][h + x % 2] += c
                # A colour switch exposes x vertices for the h permanent ends.
                if x >= h:
                    counts[m + x][h + (x + h) % 2] += c
    return counts


def forest_bound(prefixes):
    """One majorant for each of K_even, K_odd, H, per orientation."""
    N = len(prefixes) - 1
    even, odd, free = ([0] * (N + 1) for _ in range(3))
    for m, row in enumerate(prefixes):
        sums = [0]
        for count in row:
            sums.append(sums[-1] + count)
        for k in range(1, N - m + 1):
            # First full cut j beyond m is h or h+1, with j <= k.
            pinned = odd if k % 2 else even
            pinned[m + k] += sums[min(k, m + 1)] + sums[min(k + 1, m + 1)]
            # A free final vertex uses two fewer odds and allows at most four endings.
            if k >= 3 and k % 2:
                free[m + k] += 4 * sums[min(k - 1, m + 1)]
    return list(map(max, zip(even, odd, free)))


def conv(a, b, n):
    return sum(a[i] * b[n - i] for i in range(n + 1))


def renewal_tables(forest):
    """Return bounds on J, J+numerator and M. M[1..K] is exact."""
    exe = build('bounds', ['bounds.cpp'])

    def table(mode, window=L):
        return run(f'{mode}{window}', lambda: [exe, str(window), '200', mode], 200)[1:]

    em = table('em')
    e, m = ([row[i] // 2 for row in em] for i in (0, 1))
    # Endpoint counts D_k (words from A to either cut) satisfy D = M + M*D.
    d, modulus = [0] * (K + 1), 1
    env = dict(os.environ)
    env.pop('PARITY', None)
    for p in primes(3):
        rows = run(f'end{K + 1}.{p}', lambda: [solver(p, False), str(K + 1), 'endpoint'],
                   K + 1, env)
        modulus = combine([d], modulus, rows[2:], p)
    bound = disjoint_bound(K + 1)
    if modulus <= max(bound) or any(x > bound[i + 1] for i, x in enumerate(d)):
        raise ArithmeticError('invalid endpoint counts')
    exact = [0] * (K + 1)
    for i in range(1, K + 1):
        exact[i] = d[i] - conv(exact, d, i)
        if not 0 <= exact[i] <= m[i] or (i < L and exact[i] != m[i]):
            raise ArithmeticError(f'inconsistent M at {i}')
        m[i] = exact[i]

    if forest:
        joint = forest_bound([[1]] + table('forest', FOREST_WINDOW))
        # I (specified first cut) <= half the ordered joint-free count.
        e.append(0)  # J[0] = 0, so E[200] is never needed.
        extra = [0] + [conv(joint, e, n) for n in range(1, 201)]
    else:
        joint = [0] + [row[0] for row in table('g')]
        extra = [0] + [2 * conv(e, e, n - 1) for n in range(1, 201)]
    return joint, [x + y for x, y in zip(joint, extra)], m


def interval(tables, values, n, forest):
    """Bound the next coefficient of (1-M)(F-J) after multiplying by b-a*z."""
    joint, upper, middle = tables
    a, b = (0, 1) if forest else (values[SEED], values[SEED - 1])
    lo = a * (values[n - 1] - upper[n - 1])
    hi = a * values[n - 1] + b * upper[n]
    for i in range(1, n):
        j = n - i
        delta = b * values[j] - a * values[j - 1]
        lower, higher = delta - b * joint[j], delta + a * joint[j - 1]
        # An uncertain nonnegative multiplier may vanish, regardless of sign.
        lo += middle[i] * (lower if i <= K else min(0, lower))
        hi += middle[i] * (higher if i <= K else max(0, higher))
    return max(0, -(-lo // b)), hi // b


def reference(kind):
    filename = {'A': 'values.csv', 'D': 'values-D.csv'}.get(kind, 'values-BC.csv')
    with (DATA / filename).open(newline='') as f:
        rows = csv.reader(f)
        next(rows)
        return {int(n): int(x) for n, x in rows}


def counts(kind, N, gpu=False, direct=False):
    forest = kind != 'A'
    seed = N if direct else min(N, SEED)
    bound = forest_bound(unrestricted_prefixes(seed)) if forest else disjoint_bound(seed)
    tables = renewal_tables(forest) if N > seed else None
    residues_crt = [[0] * (N + 1) for _ in range(3 if forest else 1)]
    values = [[0] for _ in residues_crt]
    modulus = 1
    candidates = iter(primes(9))  # both direct bounds are below the nine-prime product
    # Reconstruct in rank order. At each step all earlier coefficients are exact.
    for n in range(1, N + 1):
        for column, known in zip(residues_crt, values):
            if n <= seed:
                lo, hi = 0, bound[n]
            else:
                lo, hi = interval(tables, known, n, forest)
            # Forest channels count one orientation. The solver emits both.
            while modulus <= hi - lo:
                p = next(candidates)
                rows = residues(N, p, forest, gpu)
                if any(len(row) != len(values) or any(not 0 <= x < p for x in row) for row in rows):
                    raise ValueError(f'invalid residues modulo {p}')
                if forest:
                    half = (p + 1) // 2
                    rows = [[x * half % p for x in row] for row in rows]
                for old, incoming in zip(values, zip(*rows)):
                    if any(x % p != y for x, y in zip(old[1:], incoming)):
                        raise ArithmeticError(f'inconsistent prefix modulo {p}')
                modulus = combine(residues_crt, modulus, rows, p)
            result = lo + (column[n] - lo) % modulus
            if result > hi:
                raise ArithmeticError(f'no representative at rank {n}')
            known.append(result)

    if not forest:
        total = values[0]
    else:
        even, odd, free = values
        total = [2 * (x + y) for x, y in zip(even, odd)]
        if kind == 'D':
            paths = reference('A')
            for n in range(2, N + 1):
                crossing = 0 if n % 2 else 2 * paths[n // 2]
                total[n] = 4 * (even[n] + free[n]) - 2 * odd[n - 1] + crossing
            total[1] = 0
    log(f'{kind} through {N}, CRT modulus {modulus.bit_length()} bits')
    expected = reference(kind)
    for n in range(2 if kind == 'D' else 1, N + 1):
        if total[n] <= 0 or (n > 1 and total[n] % 2) or (n <= 80 and total[n] != expected[n]):
            raise ArithmeticError(f'inconsistent {kind} count at {n}')
    return total


def test(gpu):
    # The cold rank-32 test needs two primes per kernel. Build independently.
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=4) as pool:
        builds = [pool.submit(solver, p, gpu, forest) for p in primes(2) for forest in (False, True)]
        for build_job in builds:
            build_job.result()
    # Independent small-rank checks from the Lie definition (paper, section 07), including D2 and D3.
    for kind, small in {'A': [1, 2, 6, 14], 'B': [2, 4, 10, 22],
                        'C': [2, 4, 10, 22], 'D': [4, 14, 22]}.items():
        start = 2 if kind == 'D' else 1
        actual = counts(kind, 32, gpu)[start:]
        expected = reference(kind)
        if actual != [expected[n] for n in range(start, 33)] or actual[:len(small)] != small:
            raise ArithmeticError(f'{kind} test failed')
        log(f'{kind} ranks {start}..32 OK')


def main():
    global CACHE
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('N', type=int, nargs='?')
    parser.add_argument('--type', choices=tuple('ABCD'))
    parser.add_argument('--gpu', action='store_true')
    parser.add_argument('--direct', action='store_true', help='use only combinatorial upper bounds')
    parser.add_argument('--test', action='store_true', help='check every type through rank 32')
    args = parser.parse_args()
    CACHE.mkdir(exist_ok=True)
    if args.test:
        if args.N is not None or args.type or args.direct:
            parser.error('use --test alone or with --gpu')
        # Exercise fresh kernels even when production residues are already cached.
        with tempfile.TemporaryDirectory(dir=CACHE) as directory:
            CACHE = Path(directory)
            test(args.gpu)
        return
    start = 2 if args.type == 'D' else 1
    if args.N is None or not start <= args.N <= 200:
        parser.error(f'expected {start} <= N <= 200')
    result = counts(args.type or 'A', args.N, args.gpu, args.direct)
    # The original no-type invocation is also used by the Pages workflow.
    print('r,F' if args.type else 'n,F')
    for n in range(start, args.N + 1):
        print(f'{n},{result[n]}')


if __name__ == '__main__':
    main()
