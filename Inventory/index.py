"""Index every tracked Lean file at pinned branch tips. Run with Python 3.11+ and Git.
Usage: python index.py checkout_parent output_dir [tips.tsv]
The checkout parent must contain the three named Git repositories.
Without tips.tsv we read refs/nine-inventory/* in each local checkout.
"""
from pathlib import Path
import sys,subprocess as sp,collections,json,re,zipfile,hashlib,csv
root,out=map(Path,sys.argv[1:3])
out.mkdir(parents=True,exist_ok=True)
tips=[]
if len(sys.argv)>3:
 with Path(sys.argv[3]).open(encoding='utf8') as f:
  tips=[tuple(line.rstrip().split('\t')) for line in f.readlines()[1:]]
else:
 for repo in ['HC-PROOF','erdosternary2','erdos-weak-problems']:
  t=sp.check_output(['git','-C',root/repo,'for-each-ref','--format=%(refname:strip=2)%09%(objectname)','refs/nine-inventory/']).decode()
  for l in t.splitlines():tips.append((repo,*l.split('\t')))
tips=sorted(tips)
meta={}
files=collections.defaultdict(list)
counts=[]
# Lexical index. Skip nested block and line comments and strings, preserving line offsets.
lex=re.compile(r'/-|--|"(?:\\.|[^"\\])*"',re.S)
nest=re.compile(r'/-|-/')
def clean(src):
 result=[];i=0
 while m:=lex.search(src,i):
  result.append(src[i:m.start()]);i=m.end()
  if m[0]=='--':
   i=src.find('\n',i)
   if i<0:i=len(src)
  elif m[0]=='/-':
   depth=1
   while depth:
    z=nest.search(src,i)
    if z is None:i=len(src);break
    i=z.end();depth+=1 if z[0]=='/-' else -1
  result.append(' '+'\n'*src.count('\n',m.start(),i))
 result.append(src[i:]);return ''.join(result)
decl=re.compile(r"^\s*(?:@\[[^\n]+?\]\s*)?(?:(?:private|protected|noncomputable|public|unsafe|partial|local|scoped)\s+)*(theorem|lemma|def|abbrev|instance|inductive|structure|class|axiom|opaque|import)\s+([^\s(:\[\{]+)")
flag=re.compile(r'(?<!\w)(sorry|admit|sorryAx|native_decide|axiom|unsafe)(?!\w)')
for repo in sorted(set(r for r,b,s in tips)):
 d=root/repo
 proc=sp.Popen(['git','-C',d,'cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE)
 def read(oid):
  proc.stdin.write(oid.encode()+b'\n');proc.stdin.flush()
  hdr=proc.stdout.readline().split()
  assert len(hdr)==3,hdr
  data=proc.stdout.read(int(hdr[2]));assert proc.stdout.read(1)==b'\n'
  assert hashlib.sha1(hdr[1]+b' '+hdr[2]+b'\0'+data).hexdigest()==oid
  return data
 seen={}
 def walk(oid):
  if oid in seen:return seen[oid]
  data=read(oid);i=0;ans=[]
  while i<len(data):
   j=data.index(0,i);mode,name=data[i:j].split(b' ',1);name=name.decode('utf8','replace')
   h=data[j+1:j+21].hex();i=j+21
   if mode==b'40000':ans.extend((name+'/'+p,v) for p,v in walk(h))
   elif name.lower().endswith('.lean') and mode!=b'160000':ans.append((name,h))
  seen[oid]=ans;return ans
 for ix,(r,b,s) in enumerate(tips):
  if r!=repo:continue
  tree=read(s).splitlines()[0].split()[1].decode()
  listing=walk(tree)
  counts.append((ix,len(listing)))
  for path,h in listing:
   files[(repo,path,h)].append(ix)
   if h in meta:continue
   raw=read(h)
   txt=clean(raw.decode('utf-8-sig','replace'))
   ds=[];fs=[]
   for ln,line in enumerate(txt.splitlines(),1):
    m=decl.match(line)
    if m:ds.append((ln,*m.groups()))
    fs.extend((ln,f) for f in flag.findall(line))
   meta[h]=(len(raw),ds,fs)
 proc.stdin.close();assert proc.wait()==0
 print(repo,len(seen),len(meta),len(files),flush=True)
def write(n,head,values):
 with (out/n).open('w',encoding='utf8',newline='') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(head.split());w.writerows(values)
write('tips.tsv','repo branch commit',tips)
write('sizes.tsv','tip_ID Lean_paths',counts)
write('files.tsv','repo path blob tip_IDs',((r,p,h,','.join(map(str,a))) for (r,p,h),a in sorted(files.items())))
write('declarations.tsv','blob line kind identifier',((h,*z) for h in sorted(meta) for z in meta[h][1]))
write('flags.tsv','blob line token',((h,*z) for h in sorted(meta) for z in meta[h][2]))
write('blobs.tsv','blob bytes indexed_names flags',((h,v[0],len(v[1]),len(v[2])) for h,v in sorted(meta.items())))
print(len(tips),sum(c for _,c in counts),len(meta),sum(len(v[1]) for v in meta.values()),flush=True)
