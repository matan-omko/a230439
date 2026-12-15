"""Check parity halves, merge them, and certify F(141..N) with the renewal lift (renewal.md).

Usage (from code/):
  python3 certify.py test                      # self-test: widths per N, lift 144 from saved residues
  python3 certify.py check FILE N PARITY PRIME  # check one solver output against known values
  python3 certify.py N FOLDER                  # merge FOLDER/N.p.p0 + .p1 for the needed primes, write FOLDER/F{N}.txt
"""
import os
import sys
from math import prod, log2
from pathlib import Path
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
CALLER = Path.cwd()
os.chdir(ROOT)  # lift.py reads crt/F140.txt relative to code/
sys.path.insert(0, str(ROOT))
from ref import reference
from lift import schedule, lift
from cert import table
from primes24 import primes

if not __debug__:
    raise RuntimeError('Use normal Python, with assertions enabled')
PS = primes(6, 24)
KNOWN = [('crt/F144.txt', 144, None), (f'crt/150.{PS[0]}', 150, PS[0])]


def check(path, n, a, p):
    """One parity half: n lines 'k F(k) mod p', zero off-parity, equal to every known value."""
    lines = Path(path).read_text().splitlines()
    assert len(lines) == n, (path, len(lines), n)
    v = [0]
    for i, line in enumerate(lines, 1):
        k, c = map(int, line.split())
        assert k == i and 0 <= c < p and (i % 2 == a or c == 0), (path, i, c)
        v.append(c)
    ref = reference()
    for k in range(1, min(n, len(ref) - 1) + 1):
        if k % 2 == a:
            assert v[k] == ref[k] % p, (path, k, v[k], ref[k] % p)
    for src, length, only in KNOWN:
        if only is not None and only != p:
            continue
        t = table(src, length)
        for k in range(1, min(n, length) + 1):
            if k % 2 == a:
                assert v[k] == t[k] % p, (path, src, k)
    print(path, 'OK', flush=True)
    return v


def verify_inputs():
    orig = table('crt/F144.txt', 144)
    assert orig == reference(144)
    assert orig[:141] == table('crt/F140.txt', 140)
    return orig


def passes(width):
    return next(i for i in range(1, 7) if prod(PS[:i]) > width)


def atomic_write(path, content):
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(content)
    tmp.replace(path)


def certify(n, folder):
    ref = verify_inputs()
    folder = (CALLER / folder).resolve()
    folder.mkdir(exist_ok=True)
    width, _ = schedule(n)
    count = passes(width)
    inputs = []
    for p in PS[:count]:
        even, odd = [check(folder / f'{n}.{p}.p{a}', n, a, p) for a in range(2)]
        path = folder / f'{n}.{p}'
        atomic_write(path, ''.join(f'{k} {even[k] + odd[k]}\n' for k in range(1, n + 1)))
        inputs.append((p, path))
    dst = folder / f'F{n}.txt'
    tmp = folder / f'F{n}.tmp'
    result = lift(n, 140, inputs, tmp)
    assert result[:145] == ref
    assert all(x % PS[0] == y for x, y in zip(result, table(f'crt/150.{PS[0]}', min(n, 150))))
    for p, path in inputs:
        assert all(x % p == y for x, y in zip(result, table(path, n)))
    tmp.replace(dst)
    print('certified', n, 'at', dst, 'with', count, 'primes')


def test():
    ref = verify_inputs()
    for n in [144, 150, 180, 190, 195, 200]:
        w, _ = schedule(n)
        print(n, 'width', w, 'bits', round(log2(w), 3), 'passes', passes(w))
    print(PS, prod(PS))
    files = [(p, f'crt/{150 if p == PS[0] else 144}.{p}') for p in PS[:5]]
    out = ROOT / 'results'
    out.mkdir(exist_ok=True)
    assert lift(144, 140, files, out / 'test144.txt') == ref
    print('144 agrees')


if __name__ == '__main__':
    if sys.argv[1] == 'test':
        test()
    elif sys.argv[1] == 'check':
        check(CALLER / sys.argv[2], *map(int, sys.argv[3:]))
    else:
        certify(int(sys.argv[1]), sys.argv[2])
