"""Check the three-way sieve against direct tests with smaller toy sizes."""
from itertools import combinations
from math import prod
from pathlib import Path
from subprocess import check_output
import re
import sys

exe = Path(sys.argv[1]).resolve()
scale = 10_000_000_000
for bound, size, split in ((29,3,11),(47,5,23),(61,7,31),(73,9,43)):
    primes = [x for x in range(2,bound+1) if all(x%d for d in range(2,x))]
    initial = primes[:size]
    thresholds = (1,scale,13*scale//10,
        sum(-(-scale//p) for p in initial)-scale//15)
    counts = {m:[0,0,0] for m in thresholds}
    for S in combinations(primes,size):
        b = sum(p>=split for p in S)
        if 2 not in S or b>2:
            continue
        D = prod(S)
        C = sum(D//p for p in S)
        if C%4!=1 or any(pow(C,(p-1)//2,p)!=1 for p in S if 2<p<=initial[-1]):
            continue
        w = sum(-(-scale//p) for p in S)
        for m in thresholds:
            counts[m][b] += w>=m
    for m,expect in counts.items():
        for bits in (0,2,10):
            out = check_output([exe,*map(str,(bound,size,split,m,bits))],text=True)
            assert list(map(int,re.findall(r'passed=(\d+)',out))) == expect
    print(bound,size,split,counts)
