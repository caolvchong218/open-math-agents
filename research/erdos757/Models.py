"""Exact checks for saturated (4,5)-sets. Python 3.10+, no dependencies."""
from itertools import combinations, product
from math import gcd
if not __debug__: raise RuntimeError("assertions required")
def check(A):
    if len(set(A))!=len(A): return False
    sums={}
    for a,b in combinations(A,2):
        if a+b in sums: return False
        sums[a+b]={a,b}
    triples=[sums[2*a]|{a} for a in A if 2*a in sums]
    return len(triples)==len(A)-2 and all(len(t&u)<2 for t,u in combinations(triples,2))

def model(s):
    M=2**s-1
    t=[1]+[2*(i%2) for i in range(s-1)]
    if s%6==4: t[s-3]=1
    x=sum(a*2**(s-1-i) for i,a in enumerate(t))
    A=[0,M,2*M]
    for a in t:
        A.append(x)
        x=2*x-a*M
    assert x==A[3] and check(A) and gcd(*A)==1
    return sorted(A)
for s in [3,*range(5,101)]:
    A=model(s)
    if s==5: print("eight-point example:",A)
print("Construction checked through size 103 except size 7.")
for w in range(30,5,-1):
    sets=[]
    for I in combinations(range(1,w),5):
        A=(0,*I,w)
        if gcd(*A)==1 and check(A):
            assert all(len({b-a for a,b in combinations(B,2)})>=5 for B in combinations(A,4))
            sets.append(A)
    if sets:
        print("size 7 maximum:",w,"count:",len(sets),"example:",sets[0])
        break
else:
    raise AssertionError("no size 7 example")
