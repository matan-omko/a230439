from pathlib import Path
import sys
from ref import reference
def load(n,p,path,parity):
    data=[0]+[int(line.split()[1]) for line in path.read_text().splitlines()]
    assert len(data)==n+1
    ref=dict(enumerate(reference()))
    for i in range(1,n+1):
        if i%2!=parity:assert data[i]==0
        elif i in ref:assert data[i]==ref[i]%p,(i,data[i],ref[i]%p)
    return data
n,p,o=map(int,sys.argv[1:])
base=Path('crt')/f'{n}.{p}'
name=Path(str(base)+f'.p{o}')
tmp=Path(str(name)+'.tmp')
a=load(n,p,tmp,o)
tmp.replace(name)
print('checked parity',o,'mod',p,'against every reference through',min(n,len(reference())-1))
other=Path(str(base)+f'.p{1-o}')
if other.exists():
    b=load(n,p,other,1-o)
    base.write_text(''.join(f'{i} {a[i]+b[i]}\n' for i in range(1,n+1)))
    print('merged',base)
