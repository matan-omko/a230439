"""Joint-renewal certificate, using only integer bounds and CRT.

Usage: python3 lift.py check
       python3 lift.py 144   # using 5 large primes, seed through 140
       python3 lift.py 200   # requires the six 200 residue tables
"""
from pathlib import Path
from math import log2,prod
from renew import interval,prepare
from cert import table
from primes24 import primes
import sys

def schedule(N,seed=140,L=22):
    assert seed<N<=seed+64 and N<=200
    f=table('crt/F140.txt',seed)+[0]*(N-seed)
    data=prepare(L,200)
    sizes=[]
    for n in range(seed+1,N+1):
        # Replacing unknown earlier terms by zero translates both rational
        # endpoints by exactly the same amount. Rounding may add one integer.
        a,b=interval(data,f,n,known=seed)
        sizes.append(b-a+2)
    m=max(sizes)
    return m,data

def lift(N,seed,inputs,dest):
    width,data=schedule(N,seed)
    f=table('crt/F140.txt',seed)
    modulus=1
    z=[0]*(N+1)
    for p,source in inputs:
        vals=table(source,N)
        assert all(x%p==y for x,y in zip(f,vals))
        inv=pow(modulus,-1,p)
        for n in range(seed+1,N+1):
            assert 0<=vals[n]<p
            z[n]+=modulus*((vals[n]-z[n])*inv%p)
        modulus*=p
    print('max width',width,'product',modulus)
    assert width<modulus
    for n in range(seed+1,N+1):
        a,b=interval(data,f,n,known=seed)
        c=a+(z[n]-a)%modulus
        assert a<=c<=b and b-a+1<=width and c>0 and c%2==0
        f.append(c)
    Path(dest).write_text(''.join(f'{n} {f[n]}\n' for n in range(1,N+1)))
    return f

if __name__=='__main__':
    if sys.argv[1]=='check':
        f=lift(140,120,[(p,'crt/140.'+str(p)) for p in primes(4,21)+primes(1,24)],'crt/lift140.txt')
        assert f==table('crt/F140.txt',140)
        print('120 to 140 agrees with direct CRT')
        for N in [144,150,170,180,190,195,200]:
            w,_=schedule(N)
            k=next(i for i in range(1,8) if prod(primes(i,24))>w)
            print('N',N,'max width',w,'bits',round(log2(w),4),'passes',k,'product',prod(primes(k,24)))
    else:
        n=int(sys.argv[1])
        w,_=schedule(n)
        k=next(i for i in range(1,8) if prod(primes(i,24))>w)
        files=[]
        for i,p in enumerate(primes(k,24)):
            size=150 if n<=150 and i==0 else n
            files.append((p,f'crt/{size}.{p}'))
        f=lift(n,140,files,f'crt/F{n}.txt')
        for j in range(141,n+1):print(j,f[j])
