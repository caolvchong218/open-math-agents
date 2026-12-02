"""Rebuild a reweighted proof of the lower bound in Erdos problem 757.

Run with Python >= 3.9 in an empty output directory. No archive is
extracted. The generated files retain the upstream Apache-2.0 license.
Source from Christopher Gilson, Erdos757-palomar, revision below.
This AI-assisted adaptation uses the weights 8, 7, 1 and strict bonus
3 on scale 32. The configuration tables and their witnesses are unchanged.
Some inherited comments describe the old weights. The declarations and
the final axiom reports, not the comments, specify the result.
"""
import hashlib
import io
from pathlib import Path
import re
import tarfile
import urllib.request

REV = "3497c97fb244f556808b18e3cc33e59bd25ef4c2"
REPO = "kyleglsn22-spec/Erdos757-palomar"
URL = f"https://codeload.github.com/{REPO}/tar.gz/{REV}"
DIGEST = "364a423e4e953187fbd6674da9f03b88c9c4679fbeb155bb5268e19777ce9605"

with urllib.request.urlopen(URL, timeout=90) as response:
    blob = response.read()
with tarfile.open(fileobj=io.BytesIO(blob)) as tar:
    lic = tar.extractfile(next(t for t in tar if t.name.endswith("/LICENSE"))).read().decode()
    d = {'.'.join(t.name.split('/')[1:]).removesuffix('.lean'): tar.extractfile(t).read().decode()
         for t in tar.getmembers() if t.name.endswith('.lean')}
content = ''.join(t+'\n'+d[t]+'\n' for t in sorted(d))
if hashlib.sha256(content.encode()).hexdigest() != DIGEST:
    raise RuntimeError("Unexpected upstream source")

seen=set()
def top(t):
    if t in seen:
        return []
    seen.add(t)
    nodes = []
    for q in re.findall(r'import (OPL\.[^ ]+)', d[t].replace('\n',' ')):
        nodes.extend(top(q))
    return nodes+[t]

allnames=top("OPL.HenningYeoK.Theorem6")
a,b,c,s=8,7,1,3
subs={4009:a,3990:b,983:c,1021:s,12027:3*a,11970:3*b,
      10004:3*b-2*c,11005:21,17000:32,51000:96,34000:64,
      2042:2*s,8018:2*a,7980:2*b,6014:2*b-2*c}
weighted={'Basic','BitCheck','Claim43','Claim44','Claim46','Claim5','Theorem7',
          'Count','Framework','HrBit','LocalDel','LocalDelW','Star5','Theorem6'}

def replace_weights(text, replacements):
    return re.sub(r'\b\d+\b',lambda m:str(replacements.get(int(m.group()),int(m.group()))),text)

def adapt(t,k):
    text=re.sub(r'(?m)^module$|^.*import .*$|^@\[expose\] public section$','',d[t])
    if k and t.split('.')[-1] in weighted:
        text=replace_weights(text,subs)
    return '\n/- '+t+' -/\nsection\n'+text+'\nend\n'

header=(f'/-\nModified from Christopher Gilson, github.com/{REPO} revision {REV}. '
        f'Reweighted local estimates.\n{lic}\n-/\nmodule\n')
files={}
for k in [0,1]:
    names=[t for t in allnames if ('YeoK.' in t)==bool(k)]
    dep='LowerBase' if k else 'Mathlib'
    file='LowerStrong.lean' if k else 'LowerBase.lean'
    files[file]=header+'public import '+dep+'\n@[expose] public section\n'+''.join(adapt(t,k) for t in names)

# Keep only the parts needed for sparsity and the bridge to the genuine
# Formal Conjectures definition, omitting the duplicate local statement.
body=['FourSevenths','LowerBound','EightN','ConjectureA','LowerBoundK']
for tag,ns in [('EightN','EightN'),('ConjectureA','ConjA')]:
    t='OPL.Erdos757.'+tag
    text=d[t]
    cutoff=text.rfind('/--',0,text.index('\ntheorem '))
    d[t]=text[:cutoff]+'\nend OpenProblemsLab.E757.'+ns+'\n'
name='OPL.Erdos757.LowerBoundK'
text=d[name].replace("nine001_le_sSup","sidon_le_sSup").replace("isAdmissible_9001","isAdmissible_reweighted")
d[name]=replace_weights(text,{**subs, 7999:15, 9001:17})
files['LowerSidon.lean']=(header+'public import FormalConjectures.ErdosProblems.«757»\n'
    'public import LowerStrong\n@[expose] public section\n'
    +''.join(adapt('OPL.Erdos757.'+t,False) for t in body)
    +'\n#print axioms OpenProblemsLab.E757.LowerBoundK.isAdmissible_reweighted\n'
    '#print axioms OpenProblemsLab.E757.LowerBoundK.sidon_le_sSup\n')

for name, text in files.items():
    path=Path(name)
    if path.exists():
        if path.read_text(encoding='utf-8') != text:
            raise RuntimeError(f"Refusing to replace {name}")
    else:
        path.write_text(text,encoding='utf-8')
    print(name, hashlib.sha256(text.encode()).hexdigest())
