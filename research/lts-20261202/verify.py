"""Check the certificates using the pinned, already-built Mathlib environment."""
import argparse
import os
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parent
CF = ROOT / 'continued-fractions'
BOST = ROOT / 'bost'
GROUPS = {
    'continued-fractions': [
        (CF, s) for s in ('PrimeLeastWitness', 'PrimePowerLeast', 'ResidueOne',
                          'InverseParity', 'OddSquareLift', 'HighPowerBlock',
                          'SemiprimeInput', 'SemiprimePair',
                          'multiple1215_residue_two_mod_four', 'Divisor45', 'CubeDivisors')
    ] + [(CF/'density', s) for s in
         ('ProgressionVerifier', 'DyadicCover', 'UnimodularLength', 'AffinePeriod')],
    'bost': [(BOST, s) for s in ('BostTransport', 'Regular', 'Reduced', 'Integrated',
                                 'IntegratedConvolution', 'RegularCoefficients', 'ReducedComparison',
                                 'StableK1', 'CommonStage', 'KZero', 'FiniteKComparison',
                                 'FiniteComplexK1', 'FiniteGroupK1', 'ScalarKZero', 'GroupAugmentation',
                                 'BlockPaths', 'GroupLaw', 'PaddingBlocks', 'StableGroup', 'FiniteKOneGroup')]
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--part', choices=GROUPS, action='append')
    parser.add_argument('--build', type=Path, default=ROOT/'.verification')
    parser.add_argument('--lean', default='lean')
    args = parser.parse_args()
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    paths = [str(Path(s).resolve()) for s in os.environ.get('LEAN_PATH','').split(os.pathsep) if s]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), *paths]))
    parts = args.part or list(GROUPS)
    modules = []
    if 'continued-fractions' in parts:
        modules.append((ROOT, 'OMAStatements/S_oeis_a336344'))
    for part in parts:
        modules.extend(GROUPS[part])
    for folder, name in modules:
        obj = (build/name).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        print(f'Checking {name}', flush=True)
        run = subprocess.run([args.lean, '-R', str(folder), '-o', str(obj),
                              str((folder/name).with_suffix('.lean'))], env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = run.stdout.decode('utf-8', errors='replace')
        (build/(name.replace('/','_')+'.log')).write_text(output, encoding='utf-8')
        if run.returncode or 'sorryAx' in output:
            raise SystemExit(output or f'Lean returned {run.returncode} in {name}')
    if 'continued-fractions' in parts:
        import sys
        subprocess.run([sys.executable, str(CF/'density'/'joint_bound.py')], check=True)
    print(f'Verified {len(modules)} Lean modules.')


if __name__ == '__main__':
    main()
