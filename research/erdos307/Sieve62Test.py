"""Small direct tests of Sieve62.cpp, including higher reference sizes."""
from itertools import combinations
from math import prod, isqrt
from pathlib import Path
from subprocess import check_output
import re
import sys

exe = Path(sys.argv[1]).resolve()
scale = 10_000_000_000
for bound, size in ((29,3),(47,5),(61,7),(73,9),(337,3)):
    primes = [p for p in range(2,bound+1) if all(p%d for d in range(2,isqrt(p)+1))]
    ms = (size, size+1, size+3) if bound!=337 else (64,65)
    for m in ms:
        pmax = primes[min(m,64)-1]
        thresholds = (1,scale,sum(-(-scale//p) for p in primes[:size])-scale//15)
        counts = dict.fromkeys(thresholds,0)
        for rest in combinations(primes[1:],size-1):
            S = (2,*rest)
            D = prod(S)
            C = sum(D//p for p in S)
            if C%4!=1 or any(pow(C,(p-1)//2,p)!=1 for p in rest if p<=pmax):
                continue
            w = sum(-(-scale//p) for p in S)
            for t in thresholds:
                counts[t] += w>=t
        for t,expect in counts.items():
            for k in (0,2,10):
                out = check_output([exe,*map(str,(bound,size,m,t,k))],text=True)
                assert int(re.search(r'total=(\d+)',out)[1]) == expect, (bound,size,m,t,k,expect,out)
        print(bound,size,m,counts)
