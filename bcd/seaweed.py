# Brute-force count of Frobenius standard seaweeds q(S|T) = p_S ∩ p^-_T in classical Lie algebras.
# Index computed from the definition: ind q = dim q - max_xi rank( xi([x_i,x_j]) ), xi random mod p.
import sys, itertools, numpy as np
from fractions import Fraction
import sympy as sp
P = 2147483647
def realize(typ, r):
    if typ=='A':
        N=r+1; K=None; h=lambda t: list(t)       # weights t_i (traceless handled by roots)
    elif typ=='C':
        N=2*r; A=sp.Matrix(r,r,lambda i,j:1 if i+j==r-1 else 0); K=sp.BlockMatrix([[sp.zeros(r),A],[-A,sp.zeros(r)]]).as_explicit()
    elif typ=='B':
        N=2*r+1; K=sp.Matrix(N,N,lambda i,j:1 if i+j==N-1 else 0)
    elif typ=='D':
        N=2*r; K=sp.Matrix(N,N,lambda i,j:1 if i+j==N-1 else 0)
    # diagonal weight of index i as vector in Z^r (type A: Z^(r+1))
    if typ=='A': wt=[tuple(1 if k==i else 0 for k in range(N)) for i in range(N)]
    else:
        wt=[]
        for i in range(N):
            v=[0]*r
            if i<r: v[i]=1
            elif typ=='B' and i==r: pass
            else: v[N-1-i]=-1
            wt.append(tuple(v))
    groups={}
    for i in range(N):
        for j in range(N):
            w=tuple(a-b for a,b in zip(wt[i],wt[j]))
            groups.setdefault(w,[]).append((i,j))
    roots={}
    for w,ij in groups.items():
        if all(x==0 for x in w): continue
        # combos sum c_k E_{ij_k} in the algebra
        if K is None: sols=[sp.Matrix([1])] if len(ij)==1 else None; vecs=[[1]]
        else:
            cs=sp.symbols(f'c0:{len(ij)}'); X=sp.zeros(N)
            for c,(i,j) in zip(cs,ij): X[i,j]+=c
            eqs=list(X.T*K+K*X); M=sp.Matrix([[sp.diff(e,c) for c in cs] for e in eqs if e!=0]) if any(e!=0 for e in eqs) else sp.zeros(1,len(ij))
            ns=M.nullspace(); vecs=[[x for x in v] for v in ns]
        for v in vecs:
            den=sp.ilcm(1,1,*[sp.fraction(sp.nsimplify(x))[1] for x in v]); X=np.zeros((N,N),dtype=object)
            for x,(i,j) in zip(v,ij): X[i,j]=int(x*den)
            roots.setdefault(w,[]).append(X)
    # Cartan basis
    if typ=='A': H=[np.diag([1 if k==i else (-1 if k==i+1 else 0) for k in range(N)]).astype(object) for i in range(r)]
    else:
        H=[]
        for i in range(r):
            d=[0]*N; d[i]=1; d[N-1-i]=-1; H.append(np.diag(d).astype(object))
    # simple roots
    e=lambda i: tuple(1 if k==i else 0 for k in range(r if typ!='A' else N))
    sub=lambda a,b: tuple(x-y for x,y in zip(a,b)); add=lambda a,b: tuple(x+y for x,y in zip(a,b))
    if typ=='A': simple=[sub(e(i),e(i+1)) for i in range(r)]
    else:
        simple=[sub(e(i),e(i+1)) for i in range(r-1)]
        simple.append({'B':e(r-1),'C':tuple(2*x for x in e(r-1)),'D':add(e(r-2),e(r-1)) if r>=2 else None}[typ])
    S=sp.Matrix(simple).T
    coords={}
    for w in roots:
        c=S.solve(sp.Matrix(w)) if S.shape[0]==S.shape[1] else S.pinv()*sp.Matrix(w)
        coords[w]=[int(x) for x in c]
    return N,H,roots,coords
def count(typ,r):
    N,H,roots,coords=realize(typ,r)
    rng=np.random.default_rng(1)
    tot=0; res=[]
    for Smask in range(1<<r):
        for Tmask in range(1<<r):
            basis=list(H)
            for w,Xs in roots.items():
                c=coords[w]; pos=all(x>=0 for x in c); supp=[k for k in range(r) if c[k]!=0]
                inS=all(Smask>>k&1 for k in supp); inT=all(Tmask>>k&1 for k in supp)
                if (pos and inT) or ((not pos) and inS): basis+=Xs
            d=len(basis); best=0
            for _ in range(2):
                Xi=rng.integers(0,P,(N,N)).astype(object)
                M=[[int(np.sum(Xi.T*(a.dot(b)-b.dot(a))))%P for b in basis] for a in basis]
                best=max(best,rank(M))
            if d-best==0: tot+=1
    return tot
def rank(M):
    M=[row[:] for row in M]; rk=0; n=len(M); m=len(M[0]) if n else 0
    for c in range(m):
        piv=next((i for i in range(rk,n) if M[i][c]),None)
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]; inv=pow(M[rk][c],P-2,P)
        M[rk]=[x*inv%P for x in M[rk]]
        for i in range(n):
            if i!=rk and M[i][c]:
                f=M[i][c]; M[i]=[(x-f*y)%P for x,y in zip(M[i],M[rk])]
        rk+=1
    return rk
if __name__=='__main__':
    typ=sys.argv[1]
    for r in range(int(sys.argv[2]),int(sys.argv[3])+1): print(typ,r,count(typ,r),flush=True)
