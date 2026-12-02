"""Integer and rational checks for DensitySquarefree.tex. Python 3.8+."""
from fractions import Fraction as F
from math import comb
if not __debug__:
    raise RuntimeError("assertions required")

B=6*10**15
D=1207
assert B**2>2**104
def order(p):
    return next(k for k in range(1,p) if pow(2,k,p)==1)
for p,k in ((1093,364),(3511,1755)):
    assert order(p)==k and pow(2,k,p*p)==1
w=1-F(372,1000)-F(1,364)-F(1,1755)
assert w>F(624,1000)
def tail(t,k,families):
    assert k*families%t==0
    return F(2*families*t*(2**(k*families//t)-1),B-1)
# Bound the small-order contribution using ceilings on the exponent.
K=90*D
S=sum(F(2*(d//104)*d*2**((K+d-1)//d),2**104)
      for d in range(D,2*D))
assert S+tail(2*D,K,1)<1000
# 10^3 < 2^10.
assert K*F(624,1000)-1000 > 20000*F(10,3)
C=[1,3,5,17,33,65,129,257]
ps=[3,5,17,11,13,43,257]
for c in C:
    q=c
    for p in ps:
        if q%p==0: q//=p
    assert q==1
    assert c==1 or ((c-1)&(c-2))==0
correction=0
for p in ps:
    k=sum(c%p==0 for c in C)
    assert pow(2,p-1,p*p)!=1
    correction+=max(0,(k-F(8,p))/order(p))
assert 8*F(624,1000)-correction>F(448,100)
assert 2**40*257**8 < B**2
assert 2**40*257**6*129**2 < 2**104
for s in range(3,9):
    lower=41*comb(s+7,8)

    assert 2*lower>=s*D
K=40*D
assert 8*D<10**4 and sum(d//104 for d in range(D,8*D))<10**6
S=F(2*10**6*8*10**4*2**80,2**104)
assert S+tail(8*D,K,8)<10000
assert K*F(448,100)-10000>60000*F(10,3)
print("Exact numerical inequalities verified for both densities.")
