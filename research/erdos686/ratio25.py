"""Exact finite certificates for Erdos 686, N=25. Run without -O."""
from fractions import Fraction
from math import prod, lcm
from decimal import Decimal, localcontext
import sys
N=25

def cutoff(k):
    s = k//2
    h = [1]
    for j in range(1,k,2):
        h = [a-j*j*b for a,b in zip(h+[0,0],[0,0]+h)]
    g = [Fraction(1)]
    for i in range(1,s+1):
        g.append((Fraction(h[i])-sum(g[j]*g[i-j] for j in range(1,i)))/2)
    D = lcm(*(t.denominator for t in g))
    g = [int(t*D) for t in g]
    r = [v*D*D for v in h]
    for i,a in enumerate(g):
        for j,b in enumerate(g):
            r[i+j] -= a*b
    while r and r[0]==0:
        r.pop(0)
    d = len(r)-1
    assert 0<=d<s and g[0]==D
    def ok(p,b):
        n=len(p)-1
        return 10*sum(abs(v)<<((n-i)*b) for i,v in enumerate(p) if i) <= abs(p[0])<<(n*b)
    b = max(k.bit_length(), (50*abs(r[0])//D).bit_length()//(s-d))
    while not (D<<((s-d)*b)>50*abs(r[0]) and ok(r,b) and ok(g,b)):
        b+=1
    return b

def slope(k,b):
    M=1<<(2*b+4)
    with localcontext() as c:
        c.prec=2*b//3+32
        v=int(Decimal(N)**(Decimal(1)/k)*M)
    assert v**k<=N*M**k<(v+1)**k
    return v,M

def convergents(a,b):
    p,q,P,Q=0,1,1,0
    while b:
        t,a,b=a//b,b,a%b
        p,q,P,Q=P,Q,p+t*P,q+t*Q
        yield P,Q

def candidates(k,b):
    v,M=slope(k,b)
    cs=list(convergents(v,M))
    U=((v+1)**2-M*M)*(k-1)**2//(2*M*M)+1
    j=0
    for i in range(b):
        A=1<<i
        if 2*A<=k+1: continue
        while j+1<len(cs) and cs[j+1][1]<=A:
            j+=1
        p,q=cs[j]
        assert q<=A and abs(v*q-p*M)*A<=M
        inv=pow(p,-1,q)
        # Upper bound for (alpha^2-1)*(k-1)^2/2, rounded up.

        first=-(U*q//A+3)
        y0=A+(-inv*first-A)%q
        x0=(p*y0+first)//q
        dx=(1-p*inv)//q
        for t in range(first,4):
            x,y=x0,y0
            y0-=inv
            x0+=dx
            if y0<A:
                y0+=q
                x0+=p
            while y<2*A:
                if y>=k+1 and x>=y+2*k and ((x ^ (k+1)) | (y ^ (k+1))) & 1 == 0:
                    yield x,y
                y+=q
                x+=p

def run(k):
    b=cutoff(k) if k%2==0 else 1024
    def H(x):
        return prod(x*x-j*j for j in range(1+k%2,k,2)) * (x if k%2 else 1)
    mods=[1009,1013,1019]
    tables=[[H(x)%m for x in range(m)] for m in mods]
    count=0
    for x,y in candidates(k,b):
        count+=1
        if all((r[x%m]-N*r[y%m])%m==0 for m,r in zip(mods,tables)):
            if (H(x%65537)-N*H(y%65537))%65537: continue
            if H(x)==N*H(y):
                raise ValueError((k,x,y))
    print(k,b,count,flush=True)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    start,stop,step=map(int,sys.argv[1:])
    for k in range(start,stop+1,step):run(k)
