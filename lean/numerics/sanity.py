#!/usr/bin/env python3
"""Independent small tests for both the orbit condition and the renewal counts."""

def mirror(mask, n):
    out = []
    for r in range(1,n+1):
        if r == n or mask & (1 << (r-1)):
            out.extend(range(r-1,len(out)-1,-1))
    return out

def one(a,b):
    i = 0
    for _ in range(len(a)-1):
        i = a[b[i]]
        if not i:
            return False
    return True

def brute(n):
    perms = [mirror(m,n) for m in range(1<<(n-1))]
    return sum(one(a,b) for a in perms for b in perms)

def pieces(n):
    # Enumerate exactly the joint-free ternary gap words, independently
    # of the count of odd blocks. A=1, B=2, no cut=0.
    g=e=m=0
    def visit(i,prev,a,b):
        nonlocal g,e,m
        if i==n-1:
            if one(mirror(a,n),mirror(b,n)):
                g+=1
                if a&1:
                    e+=1
                    m+=int(prev!=0)
            return
        visit(i+1,0,a,b)
        if prev!=2:
            visit(i+1,1,a|(1<<i),b)
        if prev!=1:
            visit(i+1,2,a,b|(1<<i))
    visit(0,0,0,0)
    return g,e,m

if __name__=='__main__':
    reference = [1,2,6,14,34,68,150,296,586,1140,2182,4130,7678,14368,26068,48248]
    G,E,M,V,F = [],[],[],[],[]
    print('n G E M V F all_pairs_check')
    for k in range(16):
        g,e,m = pieces(k+1)
        G.append(g); E.append(e); M.append(m)
        V.append(e+sum(M[i]*V[k-i] for i in range(1,k+1)))
        F.append(g+2*sum(E[i]*V[k-i] for i in range(1,k+1)))
        assert F[k]==reference[k]
        full = '-'
        if k<10:
            full=brute(k+1)
            assert full==F[k]
        print(k+1,g,e,m,V[k],F[k],full,flush=True)
