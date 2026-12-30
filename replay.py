"""List dependencies with --list, or run under lake env python replay.py [module]."""
import argparse, os, re, subprocess, sys
from pathlib import Path
base = Path(__file__).resolve().parent
root = base / 'Lean'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('module', default='ClosingAudit', nargs='?')
parser.add_argument('--list', action='store_true')
args = parser.parse_args()
seen, order = set(), []
def visit(name):
    if name in seen or name.split('.')[0] in {'Mathlib','Init','Lean','Std'}:
        return
    if not re.fullmatch(r'[a-zA-Z0-9_]+', name):
        raise SystemExit('Invalid local module name')
    src = root / (name + '.lean')
    seen.add(name)
    s = src.read_text(encoding='utf-8-sig')
    for dep in re.findall(r'(?m)^import\s+([\w.]+)',s):
        visit(dep)
    order.append(name)
visit(args.module)
if not order:
    raise SystemExit('No local modules selected')
if args.list:
    print(*order,sep='\n')
    sys.exit(0)
env=dict(os.environ)
env['LEAN_PATH']=str(root)+os.pathsep+env.get('LEAN_PATH','')
for i,key in enumerate(order):
    print(i+1,'/',len(order),key,flush=True)
    cmd=['lean','-j1','-s131072','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
         '-R',str(root),'-o',str(root/(key+'.olean')),str(root/(key+'.lean'))]
    run=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    sys.stdout.buffer.write(run.stdout)
    sys.stdout.buffer.flush()
    if run.returncode or re.search(rb'sorryAx|ofReduceBool|ofReduceNat|trustCompiler',run.stdout):
        raise SystemExit('Check '+key)
    if key=='ClosingAudit':
        reports=re.findall(rb"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",run.stdout)
        if len(reports)!=12 or any(set(map(bytes.strip,v.split(b',')))-{b'propext',b'Quot.sound',b'Classical.choice'} for _,v in reports):
            raise SystemExit('Check the axiom report')
print('Verified',len(order),'modules.')
