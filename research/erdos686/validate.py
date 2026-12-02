"""Independent check of dyadic line coverage on small denominators."""
import even, ratio25
if not __debug__:
    raise RuntimeError("enable assertions")
for alg in (even,ratio25):
    count=0
    for k in range(2,401 if alg is even else 202):
        v,M=alg.slope(k,16)
        S=set(alg.candidates(k,16))
        U=3*k if alg is even else ((v+1)**2-M*M)*(k-1)**2//(2*M*M)+1
        for y in range(k+1,65536,2):
            hi=(v+1)*y//M
            lo=max(y+2*k,-((U*M-v*y*y)//(M*y)))
            for x in range(lo,hi+1):
                if (x-y)%2==0:
                    assert (x,y) in S
                    count+=1
    print(alg.__name__,count)
ratio25.N=9
assert (54,26) in set(ratio25.candidates(3,8))
assert 26*27*28==9*12*13*14

import fast4
for k in range(2,401):
    assert list(fast4.candidates(k,16)) == list(even.candidates(k,16))
print("Original and fast enumerators agree for k=2..400, Y<65536")
