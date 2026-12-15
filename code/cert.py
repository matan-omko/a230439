"""CRT certificate from residual upper bounds and optional extra checks."""
import sys
from pathlib import Path
from math import prod,isqrt
from crt import bound
from ref import reference
def table(path,n):
    z=[0]
    for l in open(path):
        if l.startswith('#') or not l.strip():continue
        i,v=map(int,l.split())
        assert i==len(z) and v>=0
        z.append(v)
        if i==n:break
    assert len(z)==n+1,(path,n)
    return z
def certify(N,folder,L):
    r=reference(min(N,120))
    bd=bound(N)
    if L:
        b=table(f'tables/short{L}.tsv',N)
        assert all(x<=y for x,y in zip(b,bd))
        assert all(x<=y for x,y in zip(r,b))
        bd=b
    a=[0]*(N+1);m=1
    for v in sorted(Path(folder).glob(f'{N}.*')):
        if not v.suffix[1:].isdigit():continue
        p=int(v.suffix[1:])
        assert p>2 and all(p%i for i in range(2,isqrt(p)+1))
        vals=table(v,N)
        assert all(x%p==y for x,y in zip(r,vals))
        u=pow(m,-1,p)
        for i in range(1,N+1):
            assert 0<=vals[i]<p
            a[i]+=m*((vals[i]-a[i])*u%p)
        print(p,'OK')
        m*=p
    print('modulus',m,'upper bound',max(bd))
    assert max(bd)<m
    assert all(0<a[i]<=bd[i] and (i==1 or a[i]%2==0) for i in range(1,N+1))
    assert a[:len(r)]==r
    for path in Path(folder).glob('*.*'):
        if not path.suffix[1:].isdigit() or not path.stem.isdigit():continue
        p=int(path.suffix[1:]);n=min(N,int(path.stem))
        assert all(x%p==y for x,y in zip(a,table(path,n)))
        print('verified',path,'through',n)
    out=Path(folder)/f'F{N}.txt'
    out.write_text(''.join(f'{i} {a[i]}\n' for i in range(1,N+1)))
    for i in range(121,N+1):print(i,a[i])
if __name__=='__main__':certify(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]))
