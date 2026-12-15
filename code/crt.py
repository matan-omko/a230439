from collections import defaultdict
from math import prod,log2
from pathlib import Path
from ref import reference
def bound(N):
    # Count pairs with disjoint proper cuts and exactly two odd blocks.
    # The parity of a side's last cut equals its odd-block count mod 2.
    w={(0,0):1}
    ans=[0]
    for i in range(1,N+1):
        z=defaultdict(int)
        s=0
        for (a,b),c in w.items():
            x=a+((a^i)&1)
            y=b+((b^i)&1)
            if x+y==2:s+=c
            z[a,b]+=c
            if x+b<=2:z[x,b]+=c
            if a+y<=2:z[a,y]+=c
        ans.append(s);w=z
    return ans
def reconstruct(N,folder):
    r=dict(enumerate(reference(120)))
    f=[0]*(N+1);m=1;ps=[]
    for name in sorted(Path(folder).glob(str(N)+'.*')):
        if not name.suffix[1:].isdigit():continue
        p=int(name.suffix[1:])
        data=name.read_text().splitlines()
        assert len(data)==N,(name,len(data))
        ps.append(p)
        u=pow(m,-1,p)
        for i,l in enumerate(data,1):
            n,v=map(int,l.split())
            assert i==n and 0<=v<p and (n not in r or r[n]%p==v),(name,n,r.get(n),v)
            f[n]+=m*((v-f[n])*u%p)
        m*=p
    print('primes',ps,'product',m,'verified against every reference through',min(120,N))
    b=bound(N)
    assert max(b)<m,(max(b),m)
    assert all(0<f[i]<=b[i] and (i==1 or f[i]%2==0) for i in range(1,N+1))
    out=Path(folder)/f'F{N}.txt'
    out.write_text(''.join(f'{i} {f[i]}\n' for i in range(1,N+1)))
    print('certified up to',N,'max bound',max(b))
    for n in range(121,N+1):print(n,f[n])
if __name__=='__main__':
    import sys
    if len(sys.argv)==1:
        b=bound(200)
        for n in [64,120,128,132,136,138,140,160,170,180,190,200]:print(n,b[n],log2(b[n]))
    else:reconstruct(int(sys.argv[1]),sys.argv[2])
