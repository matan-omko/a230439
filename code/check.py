import sys
from ref import reference
p=int(sys.argv[1])
r=dict(enumerate(reference()))
for name in sys.argv[2:]:
    m=0
    for l in open(name):
        n,v=map(int,l.split())
        assert n==m+1 and (n not in r or v==r[n]%p),(name,n,v,r[n]%p)
        m=n
    print(name,p,'verified',m)
