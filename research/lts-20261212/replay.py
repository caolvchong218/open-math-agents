"""Rebuild the supplied Lean sources using the pinned installed dependencies.

Usage: python replay.py PATH_TO_FORMAL_CONJECTURES [erdos68|erdos539|all]
The checkout must use Lean4.33.1 and already contain its library cache.
All build artifacts are retained under this bundle's build directory.
"""
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
fc = Path(sys.argv[1]).resolve()
group = sys.argv[2] if len(sys.argv) > 2 else 'all'
assert group in {'all','erdos68','erdos539'}
assert (fc/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.33.1'
orders = {
    'erdos68': ['Farey','Enclosure','Witness','WitnessExtra','Compute','ComputeExtra',
                'AccumulatorSpec','Final'],
    'erdos539': ['FixedBeta','AnchorScalar','FixedValues','Equality','All64',
                 'Constants','Coefficients','SharpCoefficients','Propagation','CheckAll'],
}
for name, modules in orders.items():
    if group not in {'all',name}:
        continue
    build = root/'build'/name
    build.mkdir(parents=True,exist_ok=True)
    packages = fc/'.lake/packages'
    libs = [build,packages/'mathlib/.lake/build/lib/lean',fc/'.lake/build/lib/lean']
    libs += [p/'.lake/build/lib/lean' for p in packages.iterdir()
             if p.is_dir() and p.name != 'mathlib']
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)))
    for module in modules:
        source = root/name/(module+'.lean')
        with (build/(module+'.audit.txt')).open('w',encoding='utf-8') as output:
            result = subprocess.run(['lean','+leanprover/lean4:v4.33.1',
                                     '-o',str(build/(module+'.olean')),str(source)],
                                    cwd=source.parent,env=env,stdout=output,stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit('Check failed: '+str(build/(module+'.audit.txt')))
        audit = (build/(module+'.audit.txt')).read_text(encoding='utf-8')
        if 'sorryAx' in audit:
            raise SystemExit('Unexpected sorryAx: '+module)
        print(name+'/'+module+': passed',flush=True)
