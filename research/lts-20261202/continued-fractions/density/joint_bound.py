"""Exact CRT density bound for the 6 mod 32 branch of OEIS A336344."""
import csv
import re
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path

HERE=Path(__file__).resolve().parent
def prime(n):
    return n >= 2 and all(n%i for i in range(2,isqrt(n)+1))
counts={int(p):int(g) for p,g in
        (line.split() for line in (HERE/"prior-prime-counts.txt").read_text().splitlines() if line.strip())}
assert set(counts)=={p for p in range(3,4094) if prime(p)}
def decimal(x):
    with localcontext() as ctx:
        ctx.prec=28
        return Decimal(x.numerator)/Decimal(x.denominator)

def complete_rows(p):
    rows=defaultdict(dict)
    with (HERE/p).open(encoding="utf-8-sig") as src:
        for row in csv.reader(src):
            if row and row[0].isnumeric() and len(row) in (4,6):
                row=tuple(map(int,row))
                rows[row[0]][row[1]]=row[2:]
    return {p:rs for p,rs in rows.items() if set(rs)==set(range(3,128,16))}
# Recount the certificate directly from the Lean declarations.
source=(HERE/'DyadicCover.lean').read_text(encoding='utf-8-sig')
rows=[tuple(map(int,r)) for r in re.findall(r'⟨(\d+),(\d+),⟨',source)]
assert len(rows)==260 and len(set(rows))==260
M=max(m for r,m in rows)
covered=set()
for r,m in rows:
    assert r%32==6 and 0<=r<m and M%m==0
    section=set(range(r,M,m))
    assert not (section & covered)
    covered.update(section)
assert M==131072 and len(covered)==1009
print("Lean progressions",len(rows),"cover",len(covered),"of",M//32,"branch residues")
joint=complete_rows("joint211.csv")
dyad=complete_rows("conditional.csv")
h=max(dyad)
assert set(joint)=={p for p in counts if p<=max(joint)}
for p,rs in joint.items():
    for c,(tot,fixed,remaining,gain) in rs.items():
        assert tot==p**3 and fixed==p*(p*p-counts[p]) and remaining+gain==fixed
base=prod(Fraction(p*p-g,p*p) for p,g in counts.items())
w=[]
for c in range(3,128,16):
    total,miss=dyad[h][c]
    factor=prod(Fraction(rs[c][2],rs[c][1]) for rs in joint.values())
    w.append(Fraction(miss,8*total)*factor)
relative=sum(w)
new=base*relative
print("fixed primes",len(counts),"additional affine primes",len(joint),"through",max(joint),"dyadic shifts through",h)
for name,x in (("previous conditional density",base),("new conditional density",new),("ratio",relative)):
    print(name,decimal(x))
assert max(joint)==211 and h==2048
assert new < Fraction(579323,10**28)

