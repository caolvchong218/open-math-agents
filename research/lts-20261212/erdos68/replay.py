"""Rebuild the complete certificate with the project's pinned Lean environment.

Requires the surrounding LeftToSolve checkout and its populated .oma/fc cache.
No native_decide is used. This rebuild may take several minutes.
"""
import json
import os
import argparse
from pathlib import Path
import subprocess
import time


def main():
    root = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument('--fc', type=Path, help='Path to the pinned formal-conjectures checkout')
    args = parser.parse_args()
    candidates = [parent / '.oma/fc' for parent in root.parents]
    candidates += [parent / 'fc' for parent in root.parents if parent.name == '.oma']
    fc = args.fc or next((p for p in candidates if (p / 'lean-toolchain').is_file()), candidates[0])
    if not (fc / 'lean-toolchain').is_file():
        raise SystemExit('Expected the pinned formal-conjectures checkout at ' + str(fc))
    toolchain = (fc / 'lean-toolchain').read_text().strip()
    paths = [root, fc / '.lake/build/lib/lean']
    paths += [package / '.lake/build/lib/lean' for package in (fc / '.lake/packages').iterdir()
              if package.is_dir()]
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(map(str, paths))
    files = ['Farey', 'Witness', 'WitnessExtra', 'Compute', 'ComputeExtra', 'Decimal',
             'Enclosure', 'AccumulatorSpec', 'Final']
    started = time.monotonic()
    for name in files:
        result = subprocess.run(['lean', '+' + toolchain, '-o', name + '.olean', name + '.lean'],
                                cwd=root, env=env, text=True, capture_output=True)
        log = result.stdout + result.stderr
        (root / (name + '.audit.txt')).write_text(log, encoding='utf-8')
        print(json.dumps({'module': name, 'exit_code': result.returncode,
                          'elapsed_seconds': round(time.monotonic() - started, 2)}), flush=True)
        if result.returncode or 'sorryAx' in log:
            raise SystemExit(log)
    print((root / 'Final.audit.txt').read_text())


if __name__ == '__main__':
    main()
