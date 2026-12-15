"""Reference values F(1..n) from ../data/values.csv, as a list with a leading 0."""
import csv
from pathlib import Path
CSV=Path(__file__).resolve().parent.parent/'data'/'values.csv'
def reference(n=None):
    with open(CSV,newline='') as f:
        rows=[(int(r['n']),int(r['F'])) for r in csv.DictReader(f)]
    assert [i for i,_ in rows]==list(range(1,len(rows)+1))
    z=[0]+[v for _,v in rows]
    if n is not None:
        assert n<len(z),(n,len(z)-1)
        z=z[:n+1]
    return z
