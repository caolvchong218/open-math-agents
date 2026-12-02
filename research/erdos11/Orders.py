"""Check small orders. Input two files from Chai Wah Wu's
postvakje/Reformatted-Cunningham-Project-tables, commit
dff2e282ff15399b16b4fb840a410aa2a37076b7. Run without -O.
Use PARI/GP on the generated checks.gp and verify its success marker.
"""
import json, hashlib, math
from collections import Counter
from pathlib import Path
if not __debug__:
    raise RuntimeError("assertions required")
tab={}
for sign,digest in [('-','ba4b26c692c25808e173f9b64e29c315e9c50c0198a1ad25c88dd237d2257f1c'),
                    ('+','6c6c2698354a5946d249c679e82bd95dc33a7e01ad49dc3384de88590b8ea177')]:
    data=Path("c"+sign+".json").read_bytes()
    assert hashlib.sha256(data).hexdigest()==digest
    tab[sign]=json.loads(data)["table2"+sign+"_data"]
primes=set()
hits=[]
for d in range(2,1207):
    # An odd prime of even order d with order unchanged mod p^2
    # must have p^2 dividing 2^(d/2)+1.
    if d%2==0 and str(d//2) in tab['+']:
        factors=tab['+'][str(d//2)]
        target=2**(d//2)+1
    else:
        factors=tab['-'][str(d)]
        target=2**d-1
    assert all(type(p)==int and p>=2 for p in factors)
    assert math.prod(factors)==target
    primes.update(factors)
    for p,k in Counter(factors).items():
        if k>=2 and (p-1)%d==0 and all(pow(2,j,p)!=1 for j in range(1,d) if d%j==0):
            assert pow(2,d,p*p)==1
            hits.append((d,p))
print('prime checks:',len(primes),'max bits:',max(primes).bit_length(),'repeated at exact order:',hits)
assert hits==[(364,1093)]
with open("checks.gp","w",encoding="ascii") as out:
    print('nchecked=0;',file=out)
    for p in sorted(primes):
        print(f'if(isprime({p}),nchecked++,quit(1));',file=out)
    print(f'if(nchecked!={len(primes)},quit(2));print("VERIFIED ",nchecked);quit(0)',file=out)
