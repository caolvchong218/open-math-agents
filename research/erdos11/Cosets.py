"""Exact coset separation test. First run Orders.py and its PARI check.
gmpy2 is optional for speed. Never run with -O.
"""
import json, hashlib, sys
from collections import Counter
from fractions import Fraction as F
from math import prod
from pathlib import Path
try:
    from gmpy2 import mpz, gcd
except ImportError:
    mpz=int
    from math import gcd
if not __debug__:
    raise RuntimeError("assertions required")
data=Path("c+.json").read_bytes()
assert hashlib.sha256(data).hexdigest()=='6c6c2698354a5946d249c679e82bd95dc33a7e01ad49dc3384de88590b8ea177'
table=json.loads(data)['table2+_data']
B=6*10**15
D=1207
cs=[1]; ks=Counter()
for r in range(1,53):
    ps=table[str(r)]
    assert prod(ps)==2**r+1
    if len(set(ps))==len(ps):
        cs.append(2**r+1)
        ks.update(ps)
n=len(cs)
assert n==41 and max(cs)<B
corr=0
for p,k in ks.items():
    d=next(i for i in range(1,105) if pow(2,i,p)==1)
    assert pow(2,d,p*p)!=1
    corr+=max(0,(k-F(n,p))/d)
assert n*F(624,1000)-corr > F(2156,100)
K=68*D
T=2*n*D
small=F(2*sum(d//104 for d in range(D,T))*n*T*2**68,2**104)
large=F(2*n*T*(2**34-1),B-1)
assert small+large < 10000
assert K*F(2156,100)-10000 > 520000*F(10,3)
print("Moment bounds OK. Checking cosets.", flush=True)
def cyclo(d):
    terms=[(d,1)]
    u=d
    p=2
    while u>1:
        if p*p>u: p=u
        if u%p==0:
            terms += [(a//p,-sign) for a,sign in terms]
            while u%p==0: u//=p
        p+=1
    top=prod((mpz(1)<<a)-1 for a,s in terms if s==1)
    bottom=prod((mpz(1)<<a)-1 for a,s in terms if s==-1)
    q,r=divmod(top,bottom)
    assert not r
    return q
def check(k):
    groups=[];a=0
    for l in range(k):
        size=n//k+int(l<n%k)
        if size>1: groups.append(cs[a:a+size])
        a+=size
    assert a==n
    pairs=0
    for d in range(k*D,(k+1)*D):
        m=cyclo(d)
        for group in groups:
            v=[pow(mpz(c),d,m) for c in group]
            for i,x in enumerate(v):
                for y in v[:i]:
                    g=gcd(m,x-y)
                    assert g<B*B,(d,x,y,g)
                    pairs+=1
    print("checked",k,pairs,flush=True)
lo,hi=map(int,sys.argv[1:]) if sys.argv[1:] else (1,n)
assert 1<=lo<hi<=n
for k in range(lo,hi): check(k)
print("VERIFIED",lo,hi,flush=True)
