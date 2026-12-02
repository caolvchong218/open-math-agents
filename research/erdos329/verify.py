"""Check a finite LP dual certificate by exact arithmetic."""
from fractions import Fraction as F
from pathlib import Path
import json

target = F(735,1000)
scale = 10**8
def constraints(m,n):
    for i in range(n+1):
        for j in range(i,n-i+1):
            yield (i,j,i+j),2
    for i in range(n+1-m):
        yield (i,i+m),1
    for i in range(n+1):
        yield (i,),1

def interval(m,n,weights):
    assert type(m) is int and type(n) is int and 0<m<=n
    terms=list(constraints(m,n))
    used=[0]*(n+1)
    total=0
    for k,w in weights:
        assert type(k) is int and 0<=k<len(terms) and type(w) is int and w>=0
        ix,rhs=terms[k]
        for j in ix: used[j]+=w
        total+=w*rhs
    total+=sum(max(0,scale-x) for x in used)
    return (F(total,m*scale)/target)**2,F(2*n+1,2*m)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions must be enabled")
    hi=1/target**2
    rows=json.loads(Path(__file__).with_name("lifts.txt").read_text())
    for row in rows:
        left,right=interval(*row)
        assert left<hi<=right
        hi=left
    assert hi<=(3*target/2)**2
    print(len(rows), "intervals verified, constant", target)

