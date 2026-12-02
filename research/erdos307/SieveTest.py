"""Regression tests for Sieve.cpp against direct support enumeration."""
from math import prod
from pathlib import Path
from subprocess import check_output
import re
import sys

exe = Path(sys.argv[1]).resolve()
scale = 100_000_000
for bound in (2, 7, 29, 43, 59):
    primes = [n for n in range(2, bound+1) if all(n % d for d in range(2,n))]
    thresholds = (1, scale, 120_000_000, 160_000_000, 2*scale)
    hist = dict.fromkeys(thresholds, 0)
    for b in range(1, 2**len(primes),2):
        S = [q for i,q in enumerate(primes) if b>>i & 1]
        D = prod(S)
        C = sum(D//p for p in S)
        if C%4 != 1:
            continue
        # Direct test with no parity matrix, Gaussian elimination, or syndrome table.
        if any(pow(C,(p-1)//2,p)!=1 for p in S if p>2):
            continue
        mass = sum(-(-scale//q) for q in S)
        for m in hist:
            hist[m] += mass>=m
    for m,c in hist.items():
        for k,s in ((0,0),(3,3),(3,8),(6,6)):
            out = check_output([exe,str(bound),str(k),str(s),str(m)],text=True)
            assert int(re.search(r"candidates=(\d+)",out)[1]) == c, (bound,m,k,s,out,c)
    print(bound,hist)
