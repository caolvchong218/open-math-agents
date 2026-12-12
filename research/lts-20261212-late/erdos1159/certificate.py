"""Exact PG(2,3) certificate correcting an overbroad two-conic obstruction."""
from itertools import product, combinations
from collections import Counter
import json

q = 3
points = [p for p in product(range(q), repeat=3)
          if next((x for x in p if x), None) == 1]
lines = points
incident = lambda p, l: sum(x*y for x, y in zip(p, l)) % q == 0
c1 = {p for p in points if (p[0]*p[2]-p[1]*p[1]) % q == 0}
c2 = {p for p in points if (p[0]*p[2]-2*p[1]*p[1]) % q == 0}
witness = c1 | c2
assert len(points) == 13
assert len(c1) == len(c2) == 4
assert len(witness) == 6
assert all(sum(incident(p,l) for p in points) == 4 for l in lines)
assert all(sum(incident(p,l) and incident(r,l) for l in lines) == 1
           for p,r in combinations(points,2))
assert all(sum(incident(p,l) and incident(p,m) for p in points) == 1
           for l,m in combinations(lines,2))
counts = [(l, sum(incident(p,l) for p in witness)) for l in lines]
assert min(n for _,n in counts) == 1
assert max(n for _,n in counts) == 3
profile = Counter(n for _,n in counts)
assert profile == {1:6, 2:3, 3:4}
external1 = {l for l in lines if not any(incident(p,l) for p in c1)}
external2 = {l for l in lines if not any(incident(p,l) for p in c2)}
assert len(external1) == len(external2) == 3
assert not external1 & external2
print(json.dumps({"q":q,"conic1":sorted(c1),"conic2":sorted(c2),
                  "witness":sorted(witness),"line_counts":counts,
                  "profile":dict(profile),"external1":sorted(external1),
                  "external2":sorted(external2),
                  "status":"all exact checks passed"},indent=2))
