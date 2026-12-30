"""Rebuild all local proof modules in a fresh temporary directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,shutil,subprocess as sp
base=Path(__file__).resolve().parent.parent
with TemporaryDirectory() as scratch:
    tmp=Path(scratch)
    (tmp/'Proofs').mkdir()
    shutil.copy(base/'lean-toolchain',tmp)
    for module in ['Mahler','Order','Count','Grid','Fractions','Prime','Layers','Straus','Cover','Laws','Stage2','Stage3','Stage4Data','Stage4','Residual']:
        src='Proofs/'+module+'.lean'
        shutil.copy(base/src,tmp/src)
        run=sp.run(['lean','-j1','-o',src[:-5]+'.olean',src],
                   cwd=tmp,env=dict(os.environ,LEAN_PATH=str(tmp)),
                   stdout=sp.PIPE,stderr=sp.STDOUT,encoding='utf8')
        print(run.stdout,flush=True)
        run.check_returncode()
        if 'sorryAx' in run.stdout or 'depends on axioms' not in run.stdout:
            raise RuntimeError('Invalid axiom report for '+src)
        (base/'Checks'/(module+'.log')).write_text(run.stdout.strip()+'\n',encoding='utf8',newline='\n')
