"""Run in the problem404-p2-classification folder with the pinned toolchain."""
from pathlib import Path
from subprocess import run,PIPE,STDOUT
import sys,os,time
os.environ["LEAN_PATH"]="."
for m in Path('gain_modules.txt').read_text().splitlines():
    t=time.monotonic()
    p=run(['lean','-j1','-o',m+'.olean',m+'.lean'],stdout=PIPE,stderr=STDOUT)
    Path(m+'.log').write_bytes(p.stdout)
    print(m, p.returncode, round(time.monotonic()-t,1),flush=True)
    if p.returncode or b'sorryAx' in p.stdout or b'error:' in p.stdout:
        print(p.stdout.decode(errors='ignore')[:1300],flush=True)
        raise SystemExit(1)
