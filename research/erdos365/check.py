from math import isqrt
from collections import defaultdict
X=10**10
powerful={}
for b in range(1,2155):
 if any(b%(j*j)==0 for j in range(2,isqrt(b)+1)):continue
 for a in range(1,isqrt((X+1)//b**3)+1):
  powerful[a*a*b**3]=b
assert 2155**3 > X+1
d=defaultdict(list)
for n in sorted(powerful):
 if n+1 in powerful:d[powerful[n]*powerful[n+1]].append(n)
for D,S in d.items():
 u,v=1,2*S[0]+1
 P=[]
 while v<=2*X+1:
  P.append((v-1)//2)
  u,v=v,2*(2*S[0]+1)*v-u
 assert S==P
print('pairs/classes',sum(map(len,d.values())),len(d))
print('D=2',d[2])
