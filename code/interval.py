from math import log2,prod
from primes24 import primes
from cert import table
def bounds(L,n):
    g=table(f'tables/strong{L}.tsv',n)[1:]
    e,m=zip(*(tuple(int(x)//2 for x in r.split()[1:]) for r in open(f'tables/em{L}.tsv')))
    assert all(0<=m[i]<=e[i]<=g[i] for i in range(n))
    return g,e,m
def coeff(a,b,n):
    return sum(a[i]*b[n-i] for i in range(n+1))
