# Library-wide minify of the trimmed tree: strip comments, rename library-only names, alias Mathlib names.
import os, re, json, sys, itertools, collections, subprocess
sys.path.insert(0,'/home/user/minify'); from minify import strip_comments
SRC=os.environ.get('MB_TRIM','/home/user/mb/trim'); OUT=os.environ.get('MB_MIN','/home/user/mb/min'); T=set(json.load(open('/home/user/minify/outside_tokens.json')))
PROTECT={'PoincareMT','topologicalPoincareSkeleton','smoothPoincareSkeleton'}
T|=set(open('/tmp/envdump/comps.txt',encoding='utf8').read().split('\n'))
IDC=re.compile(r"[A-Za-z_α-κμ-ωΑ-ΟΡ΢Τ-Ωϊ-ϻἀ-῾℀-⅏\U0001d49c-\U0001d59f][A-Za-z_0-9'!?α-κμ-ωΑ-ΟΡ΢Τ-Ωϊ-ϻἀ-῾℀-⅏\U0001d49c-\U0001d59f₀-₉ₐ-ₜᵢ-ᵪⱼ]*")
files={}
for dp,_,fs in os.walk(SRC):
    for f in fs:
        if f.endswith('.lean'):
            p=os.path.join(dp,f); files[os.path.relpath(p,SRC)]=open(p,encoding='utf8').read()
def split_code(s):
    parts=[]
    for line in s.split('\n'):
        if re.match(r'\s*(?:(?:public|meta|private)\s+)*import\s',line):
            parts.append((False,line+'\n')); continue
        segs=re.split(r'("(?:[^"\\\n]|\\.)*")',line)
        for k,g in enumerate(segs): parts.append((k%2==0,g))
        parts.append((False,'\n'))
    return parts
clean={}
for k,s in files.items():
    s=strip_comments(s); clean[k]='\n'.join(x.rstrip() for x in s.split('\n') if x.strip())+'\n'
print('stripped bytes',sum(len(s.encode()) for s in clean.values()),flush=True)
P={k:split_code(s) for k,s in clean.items()}
cnt=collections.Counter()
for parts in P.values():
    for c,t in parts:
        if c: cnt.update(IDC.findall(t))
        elif t.startswith('"'): PROTECT.update(IDC.findall(t))
DECL=re.compile(r"(?:^|\s)(?:def|theorem|lemma|abbrev|instance|structure|class|inductive|opaque|axiom|irreducible_def)\s+((?:[^\s:({\[⦃]*\.)?([^\s.:({\[⦃]+))")
declared=set()
for k,parts in P.items():
    for c,t in parts:
        if c:
            for mm in DECL.finditer(t): declared.add(mm.group(2))

print('protected from strings',len(PROTECT),'declared parts',len(declared),flush=True)
def gen():
    a='abcdefghijklmnopqrstuvwxyz'; r=a+a.upper()+'0123456789'
    for L in range(1,7):
        for f in a:
            for t in itertools.product(r,repeat=L-1): yield f+''.join(t)
g=gen(); taken=T|set(cnt)|PROTECT
def fresh():
    while True:
        n=next(g)
        if n not in taken: taken.add(n); return n
genfrom=lambda w: w.startswith('to') and len(w)>2 and w[2].isupper()
own=sorted([w for w in cnt if w not in T and w not in PROTECT and not w.startswith('_')],key=lambda w:-cnt[w])
mp={}
FZ=json.load(open(os.environ['MB_FREEZE']))['map'] if os.environ.get('MB_FREEZE') else {}
taken|=set(FZ.values())
for w in own:
    if genfrom(w): continue
    if w in FZ: mp[w]=FZ[w]; continue
    if FZ and w not in FZ: continue  # frozen run: names new to the library keep their long form
    n=fresh()
    if len(n)<len(w): mp[w]=n
for w in own:
    if genfrom(w) and w[2:] in mp: mp[w]='to'+mp[w[2:]]
# names generated from a declared name (simps, reassoc, mk_iff ...): follow the base name
ngen=0
for w in own:
    if w in declared or genfrom(w): continue
    ps=w.split('_')
    for i in range(len(ps)-1,0,-1):
        X='_'.join(ps[:i])
        if X in declared and X in mp:
            mp[w]=mp[X]+'_'+'_'.join(ps[i:]); ngen+=1; break
print('generated names following their base',ngen,flush=True)
print('renamed',len(mp),flush=True)
# aliases
need=json.load(open('/tmp/closure_top.json'))['need']
libsuffix=set()
for c in need:
    ps=c.split('.')
    for i in range(len(ps)): libsuffix.add('.'.join(ps[i:]))
Q=re.compile(r"(?<![\w.'])([A-Z][\w']*(?:\.[A-Za-z][\w']*)*\.[a-z][\w']*_[\w'!?]*)(?![\w'])")
qc=collections.Counter()
for parts in P.values():
    for c,t in parts:
        if c: qc.update(w for w in Q.findall(t) if all(p in T for p in w.split('.')) and w not in libsuffix)
BAD=set(json.load(open('/home/user/mb/bad_alias.json'))) if os.path.exists('/home/user/mb/bad_alias.json') else set()
al={}
for w,c in []:
    if w in BAD: continue
    if c<3: break
    n=fresh()
    if c*(len(w)-len(n))>len(w)+len(n)+10: al[w]=n
LP=':'.join(f'/home/user/lean/fc/.lake/packages/{p}/.lake/build/lib/lean' for p in ['Cli','batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','mathlib'])
os.makedirs('/tmp/al2',exist_ok=True)
while al:
    items=list(al.items()); open('/tmp/al2/ZAlias.lean','w').write('import Mathlib\n'+''.join(f'alias {n} := {w}\n' for w,n in items))
    r=subprocess.run(['/home/user/lean/lean-4.33.1-linux/bin/lean','/tmp/al2/ZAlias.lean'],env=dict(os.environ,LEAN_PATH=LP),capture_output=True,text=True)
    ln={int(x) for x in re.findall(r'ZAlias\.lean:(\d+):\d+: error',r.stdout)}
    print('alias check',r.returncode,len(ln),flush=True)
    if not ln and r.returncode==0: break
    if not ln: sys.exit('alias file failed without line errors')
    for i in ln: del al[items[i-2][0]]
json.dump({'map':mp,'alias':al},open('/home/user/mb/namemap.json','w'))
print('aliases',len(al),flush=True)
def write(k,text):
    p=os.path.join(OUT,k); os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w',encoding='utf8').write(text)
QA=re.compile('|'.join(sorted((re.escape(w) for w in al),key=len,reverse=True))) if al else None
def mini(parts):
    res=[]
    for c,t in parts:
        if c:
            if QA: t=QA.sub(lambda mt: al[mt.group(0)] if (mt.start()==0 or not re.match(r"[\w.']",t[mt.start()-1])) and not re.match(r"[\w']",t[mt.end():mt.end()+1]) else mt.group(0),t)
            t=IDC.sub(lambda mt: mp.get(mt.group(0),mt.group(0)),t)
        res.append(t)
    return ''.join(res)
import colfix
tot=0; ncol=0
for k,parts in P.items():
    t=mini(parts)
    _L,_n=colfix.fix(t.split('\n')); t='\n'.join(_L); ncol+=_n
    if al and any(QA.search(x) is None and False for x in [t]): pass
    t=re.sub(r'^((?:(?:public|meta|private)\s+)*import [^\n]*\n)',r'\1import ZAlias\n',t,count=1,flags=re.M) if al else t
    write(k,t); tot+=len(t.encode())
write('ZAlias.lean','import Mathlib\n'+''.join(f'alias {n} := {w}\n' for w,n in al.items()))
print('minified bytes',tot,'column fixes',ncol)
