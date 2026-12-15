"""A short interval for F(n), given the previous F values and endpoint counts."""
from interval import bounds,coeff,table,log2,prod,primes
from crt import bound
def endpoints():
    # D[k] counts arbitrary admissible gap words from A to any cut.
    n=65
    d=[0]*n;p=1
    for q in primes(3,24):
        z=table('tables/end.'+str(q),n)
        u=pow(p,-1,q)
        for k in range(1,n):d[k]+=p*((z[k+1]-d[k])*u%q)
        p*=q
    h=bound(n)
    assert p>max(h) and all(0<=v<=h[i+1] for i,v in enumerate(d))
    M=[0]*n
    for k in range(1,n):M[k]=d[k]-coeff(M,d,k)
    assert M[:17]==[0,1,0,0,1,0,3,0,4,2,13,4,14,14,49,30,73]
    assert M[63]==1254961908 and min(M)>=0
    return M
def prepare(L,N):
    g,e,m=bounds(L,N); m=list(m)
    M=endpoints()
    for i,v in enumerate(M):
        assert v<=m[i] and (i>=L or m[i]==v),(i,v,m[i])
        m[i]=v
    return g,e,m
def interval(data,F,n,K=64,known=140):
    # Evaluate (1-qz) [(1-M)F/z] with q=F[known]/F[known-1].
    # Terms with i<=K have exact M[i]; for all other i, n-i<=known.
    G,E,M=data
    a,b=F[known],F[known-1]
    h=n-1
    base=a*F[n-1]
    lo=base-a*(G[h-1]+2*coeff(E,E,h-1))
    hi=base+b*(G[h]+2*coeff(E,E,h))
    for i in range(1,h+1):
        j=n-i
        assert i<=K or j<=known
        delta=b*F[j]-a*F[j-1]
        lower=delta-b*G[j-1]
        upper=delta+(a*G[j-2] if j>=2 else 0)
        if i<=K:
            lo+=M[i]*lower;hi+=M[i]*upper
        else:
            lo+=M[i]*min(0,lower);hi+=M[i]*max(0,upper)
    return -(-lo//b),hi//b
if __name__=='__main__':
    real=table('crt/F140.txt',140)
    F=real+[0]*60 # placeholders translate the interval; they do not affect its width
    M=endpoints();open('tables/M64.tsv','w').write(''.join(f'{i} {v}\n'for i,v in enumerate(M)))
    for L in (14,18,20,22):
        data=prepare(L,200)
        w=[]
        for n in range(2,201):
            lo,hi=interval(data,F,n)
            if n<=140:assert lo<=F[n]<=hi,(n,lo,F[n],hi)
            w.append(hi-lo+1)
        print(L,log2(max(w)),max(w),prod(primes(6,24)))
