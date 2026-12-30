"""Rebuild the proof modules, reusing up-to-date builds between runs.

Every module is built into .lbuild (kept by the continuous integration cache).
A module is rebuilt when its source, the toolchain, or any module it imports
has changed; the effective hash of a module covers its own source and the
effective hashes of the modules it imports, so a stale build is never reused.
The axiom report of every module is written to Checks/<module>.log.
"""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess as sp

base = Path(__file__).resolve().parent.parent
build = base / '.lbuild'
(build / 'Proofs').mkdir(parents=True, exist_ok=True)
MODULES = ['Mahler', 'Order', 'Count', 'Grid', 'Fractions', 'Prime', 'Layers', 'Straus', 'Cover', 'Laws',
           'Stage2', 'Stage3', 'Stage4Data', 'Stage4', 'Density', 'Faces', 'Stage5Data', 'Stage5',
           'Stage6', 'Stage7', 'Stage8', 'Stage9', 'Stage10', 'Stage11', 'Stage12', 'Stage13', 'Stage14', 'Stage15',
           'Stage16', 'Stage17', 'Stage18', 'Stage19', 'Stage20', 'Stage21', 'Stage22', 'Stage23', 'Stage24', 'Stage25', 'Residual']
toolchain = (base / 'lean-toolchain').read_bytes()
hashes = {}


def effective(module):
    if module not in hashes:
        src = (base / 'Proofs' / f'{module}.lean').read_bytes()
        imported = re.findall(rb'^import (Proofs\.\w+)$', src, re.M)
        deps = ''.join(effective(imp.decode().split('.')[1]) for imp in imported)
        hashes[module] = hashlib.sha256(toolchain + b'\n' + deps.encode() + b'\n' + src).hexdigest()
    return hashes[module]


for module in MODULES:
    src = 'Proofs/' + module + '.lean'
    olean = build / 'Proofs' / f'{module}.olean'
    hfile = build / 'Proofs' / f'{module}.hash'
    lfile = build / 'Proofs' / f'{module}.log'
    digest = effective(module)
    if olean.exists() and lfile.exists() and hfile.exists() and hfile.read_text() == digest:
        print(f'== {module}: up to date', flush=True)
        shutil.copy(lfile, base / 'Checks' / f'{module}.log')
        continue
    print(f'== {module}: building', flush=True)
    run = sp.run(['lean', '-j1', '-o', str(olean), src],
                 cwd=base, env=dict(os.environ, LEAN_PATH=str(build)),
                 stdout=sp.PIPE, stderr=sp.STDOUT, encoding='utf8')
    print(run.stdout, flush=True)
    run.check_returncode()
    if 'sorryAx' in run.stdout or 'depends on axioms' not in run.stdout:
        raise RuntimeError('Invalid axiom report for ' + src)
    out = run.stdout.strip() + '\n'
    lfile.write_text(out, encoding='utf8', newline='\n')
    hfile.write_text(digest)
    (base / 'Checks' / f'{module}.log').write_text(out, encoding='utf8', newline='\n')
