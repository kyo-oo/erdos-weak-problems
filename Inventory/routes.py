"""Find candidate source lines in the indexed Git blobs. Includes comments.
Run python routes.py checkout_parent index_directory after index.py.
"""
import csv,re,sys,subprocess as sp
from pathlib import Path
root,index=map(Path,sys.argv[1:3])
patterns=[
 r'mahler|Z[-_ ]?number|3\s*/\s*2\s*\)\s*\^|affineOrbit_modeq|trace_reconstructs|tower_select',
 r'distinct distances?|distanceSet|distanceMultiplicity|distance[ _]set|Erdos.?93\b',
 r'hadwiger|nelson|moser spindle|chromatic|plane.?colou?r|unit.?dist.*colou?r|colou?r.*unit.?dist',
 r'inscribed square|square.?peg|jordan curve|simple closed curve|toeplitz conjecture',
 r'unit.?dist|unit pairs?|unit edges?|unit.?length|Erdos.?90\b',
 r'erd.s.?(?:straus|242\b)|egyptian|unit fraction|4\s*/\s*\(?n\b|4\s*\*\s*x\s*\*\s*y\s*\*\s*z|split_lemma',
 r'singmaster|pascal|binomial coefficient|Nat\.choose\b|multiplicit.*choose|choose.*multiplicit',
 r'odd_barriers|omega.?champ|e413_|def Barrier\b|ω\(m\)|prime.?factor.*distinct|distinct.*prime.?factor',
 r'kissing|sphere.?pack|spherical.?code|unit.?spheres?|contact.?number|D5.?root'
]
pats=[re.compile(p,re.I) for p in patterns]
seen=set()
with (index/'files.tsv').open(encoding='utf8') as f, (index/'matches.tsv').open('w',encoding='utf8',newline='') as o:
 w=csv.writer(o,delimiter='\t',lineterminator='\n')
 w.writerow(['question','blob','line','snippet'])
 git=None;repo=None
 for r,path,h,ids in csv.reader(list(f)[1:],delimiter='\t'):
  if h in seen:continue
  seen.add(h)
  if r!=repo:
   if git:git.stdin.close();assert git.wait()==0
   repo=r
   git=sp.Popen(['git','-C',root/r,'cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE)
  git.stdin.write(h.encode()+b'\n');git.stdin.flush()
  size=int(git.stdout.readline().split()[2])
  raw=git.stdout.read(size);assert git.stdout.read(1)==b'\n'
  text=raw.decode('utf-8-sig','replace')
  for q,pat in enumerate(pats,1):
   if pat.search(text):
    for i,l in enumerate(text.splitlines(),1):
     if pat.search(l):w.writerow([q,h,i,l.strip()[:240]])
 git.stdin.close();assert git.wait()==0
 print('Scanned',len(seen),'distinct Lean blobs')
