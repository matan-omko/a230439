"""Cross-check the renewal computation and all merged modular tables."""
from cert import table
from renew import interval,prepare
from pathlib import Path
from ref import reference
import sys
n=int(sys.argv[1])
f=table(f'crt/F{n}.txt',n)
assert f[:121]==reference(120)
r=reference()
assert f[:len(r)]==r[:n+1]
print('agrees with ../data/values.csv through',min(n,len(r)-1))
assert f[:141]==table('crt/F140.txt',140)
for p in sorted(Path('crt').glob('[0-9]*.*')):
    if not p.suffix[1:].isdigit() or not p.stem.isdigit():continue
    t=min(n,int(p.stem))
    q=int(p.suffix[1:])
    y=table(p,t)
    assert all(z%q==w for z,w in zip(f,y))
    print(p,'verified to',t)
if n<=184:
    for L in (14,18,20,22):
        u=prepare(L,200)
        for i in range(2,n+1):
            lo,hi=interval(u,f,i,known=120)
            assert lo<=f[i]<=hi
        print('all values in renewal enclosure at cutoff',L)
