# Fast trimmed-source writer (same rules as prune.py's write step) from a saved closure.
import os, sys, json, re, collections
root='/home/user/src/pc'; ilb=root+'/.lake/build/lib/lean'
cl=json.load(open(sys.argv[1])); OUT=sys.argv[2]
needmods=cl['modules']; needdecl=set(map(tuple,cl['needdecl']))
import os as _os
if _os.path.exists('/home/user/mb/extra_needdecl.json'): needdecl|=set(map(tuple,json.load(open('/home/user/mb/extra_needdecl.json'))))
# keep dropped modules whose non-declaration commands change name resolution or notation for importers
EFFECT=re.compile(r'^\s*(?:export\s|attribute\s*\[(?!\s*local)|(?:@\[[^\]]*\]\s*)?(?:notation|infixl?|infixr|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|declare_syntax_cat)\b)',re.M)
def _imps(m):
    p=os.path.join(root,*m.split('.'))+'.lean'
    t=open(p,encoding='utf8').read() if os.path.exists(p) else ''
    return t,re.findall(r'^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.]+)',t,re.M)
ms=set(needmods); todo=list(needmods); seen=set(needmods); extra=[]
while todo:
    m=todo.pop(); _,im=_imps(m)
    for x in im:
        if not x.startswith(('PoincareLib','PoincareConjecture','PoincareMT','Poincare')) or x in seen: continue
        seen.add(x); tx,_=_imps(x)
        if EFFECT.search(tx): extra.append(x); ms.add(x)
        todo.append(x)
print('modules kept for export/notation/attribute commands',len(extra),extra[:5],flush=True)
needmods=sorted(ms); modset0=set(needmods)
rawimp={}
def imports_of(m):
    if m not in rawimp:
        p=os.path.join(root,*m.split('.'))+'.lean'
        t=open(p,encoding='utf8').read() if os.path.exists(p) else ''
        rawimp[m]=re.findall(r'^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.]+)',t,re.M)
    return rawimp[m]
memo={}
def expand(x):
    if not x.startswith(('PoincareLib','PoincareConjecture','PoincareMT','Poincare')) or x in modset0: return [x]
    if x in memo: return memo[x]
    memo[x]=[]; r=[]
    for y in imports_of(x):
        for z in expand(y):
            if z not in r: r.append(z)
    memo[x]=r; return r
imp=re.compile(r'^(\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?)([\w.]+)\s*$')
KEEPKW=re.compile(r'(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?(?:(?:local|scoped)\s+)?(?:notation|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|declare_syntax_cat)\b',re.S)
PFX=re.compile(r'(omit|include|set_option|open|variable)\b')
def extend_prefix(s,i):
    # pull in a directly preceding "omit/include/set_option/open/variable ... in" header
    while True:
        k=i
        while k>0 and s[k-1] in ' \t\n': k-=1
        if not (s[max(0,k-3):k]==' in' or s[max(0,k-3):k]=='\nin'): return i
        # find the line that starts this header (first line at column 0 going back)
        ls=s.rfind('\n',0,k)+1
        steps=0
        while ls>0 and s[ls:ls+1] in (' ','\t') and steps<50:
            ls=s.rfind('\n',0,ls-1)+1; steps+=1
        if PFX.match(s,ls): i=ls
        else: return i

NEED=set(cl['need']); SUF=collections.defaultdict(set)
for c in NEED:
    ps=c.split('.')
    for k in range(len(ps)): SUF['.'.join(ps[k:])].add(c)
MATHC=set(l.split('\t',1)[0] for l in open('/tmp/envdump2/consts.tsv'))
LIBSUF=set()
for l in open('/home/user/deps2/deps.tsv'):
    ps=l.split('\t',2)[1].split('.')
    for k in range(len(ps)): LIBSUF.add('.'.join(ps[k:]))
def known(n):
    n2=n[7:] if n.startswith('_root_.') else n
    if n2 in SUF or n2 in MATHC: return True
    return n2 not in LIBSUF   # not a library name: leave it alone
EXPORT=re.compile(r'^(\s*export\s+)([\w.]+)(\s*)\(([^)]*)\)',re.M)
ATTR=re.compile(r'^(\s*attribute\s*\[[^\]]*\]\s+)([^\n]+)$',re.M)
def fix_export(mt):
    keep=[n for n in mt.group(4).split() if known(mt.group(2)+'.'+n)]
    return mt.group(1)+mt.group(2)+mt.group(3)+'('+' '.join(keep)+')' if keep else ''
def fix_attr(mt):
    ns=mt.group(2).split(); keep=[n for n in ns if known(n)]
    if len(keep)==len(ns): return mt.group(0)
    return mt.group(1)+' '.join(keep) if keep else ''
def inst_ok(seg):
    # every name the instance mentions must survive trimming; its own name doesn't count
    own=re.search(r"\binstance\s+([A-Za-z_][\w.'₀-₉]*)",seg)
    own=own.group(1) if own and own.group(1) not in ('priority',) else None
    return all(known(t) for t in re.findall(r"[A-Za-z_][\w.'₀-₉]*",seg) if t!=own)
PATCHES=collections.defaultdict(list)
# a `set_option ... in` whose declaration was trimmed away would otherwise scope the next variable/include/section command
_DANG_NXT=re.compile(r'^(variable|include|omit|end\b|namespace|section|open|universe|noncomputable section|set_option\s+\S+\s+\S+\s*$|$)')
def drop_dangling_in(s):
    L=s.split('\n'); out=[]
    for i,l in enumerate(L):
        if re.match(r'^set_option\s+\S+\s+\S+\s+in\s*$',l):
            j=i+1
            while j<len(L) and (L[j].strip()=='' or L[j].lstrip().startswith('--')): j+=1
            if _DANG_NXT.match(L[j] if j<len(L) else ''): continue
        out.append(l)
    return '\n'.join(out)

for P in json.load(open('/home/user/mb/patches.json')): PATCHES[P['mod']].append(P)
tot=kept=0; nloc=[0,0]
COEINST=re.compile(r'(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected)\s+)*instance\b[^:=]*?(?:\{[^}]*\}|\[[^\]]*\]|\([^)]*\)|\s)*:\s*(?:Coe|CoeFun|CoeSort|CoeTail|CoeHead|CoeOut|CoeDep|CoeTC|CoeHTCT|CoeOTC|CoeHTC)\b',re.S)
LOCINST=re.compile(r'(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected)\s+)*(?:local|scoped)\s+instance\b',re.S)
for n,m in enumerate(needmods):
    src=open(os.path.join(root,*m.split('.'))+'.lean',encoding='utf8').read(); tot+=len(src)
    lines=src.split('\n'); starts=[0]
    for x in lines: starts.append(starts[-1]+len(x)+1)
    def off(li,co):
        x=lines[li]; u=0; k=0
        while k<len(x) and u<co:
            u+=2 if ord(x[k])>0xFFFF else 1; k+=1
        return starts[li]+k
    D=json.load(open(os.path.join(ilb,*m.split('.'))+'.ilean'))['decls']
    keep=sorted((off(r[0],r[1]),off(r[2],r[3])) for d,r in D.items() if (m,d) in needdecl)
    cuts=[]
    for d,r in D.items():
        if (m,d) in needdecl: continue
        i,j=off(r[0],r[1]),off(r[2],r[3])
        if any(a<=i and j<=b for a,b in keep): continue
        cuts.append((i,j))
    cuts.sort()
    # merge nested/overlapping, then apply once
    merged=[]
    for i,j in cuts:
        if KEEPKW.match(src,i): continue
        if COEINST.match(src,i) and inst_ok(src[i:j]):
            nloc[1]+=1; continue
        if (LOCINST.match(src,i) or LOCINST.match(src,src.rfind('\n',0,i)+1)) and inst_ok(src[i:j]):
            nloc[0]+=1; continue
        i=extend_prefix(src,i)
        if merged and i<merged[-1][1]:
            merged[-1]=(merged[-1][0],max(merged[-1][1],j)); continue
        merged.append((i,j))
    parts=[];p=0
    for i,j in merged: parts.append(src[p:i]); p=j
    parts.append(src[p:]); s=''.join(parts)
    Ls=s.split('\n'); keepL=[]; skip=False
    for ln in Ls:
        if ln[:1] and not ln[:1].isspace():
            skip=bool(re.match(r'(?:example\b|#(?:check|print|eval|reduce|guard|guard_msgs|lint|exit)\b)',ln))
        if not skip: keepL.append(ln)
    out=[]; seen=set()
    for ln in keepL:
        mm=imp.match(ln)
        if mm:
            for y in expand(mm.group(2)):
                if y not in seen: seen.add(y); out.append(mm.group(1).strip()+' '+y if mm.group(1).strip().startswith('public') else 'import '+y)
            continue
        out.append(ln)
    s='\n'.join(out)
    s=EXPORT.sub(fix_export,s); s=ATTR.sub(fix_attr,s)
    for P in PATCHES.get(m,[]):
        assert s.count(P['old'])==1,(m,P['old']); s=s.replace(P['old'],P['new'])
    kept+=len(s)
    s=drop_dangling_in(s)
    # attribute lines naming a declaration of this module that was cut
    _kept={d.split('.')[-1] for d in D if (m,d) in needdecl}
    _cut={d.split('.')[-1] for d in D if (m,d) not in needdecl}-_kept
    def _fa(mt):
        ns=mt.group(2).split(); k=[n for n in ns if n.split('.')[-1] not in _cut or '.' in n and known(n)]
        if len(k)==len(ns): return mt.group(0)
        return mt.group(1)+' '.join(k) if k else ''
    s=ATTR.sub(_fa,s)
    q=os.path.join(OUT,*m.split('.'))+'.lean'; os.makedirs(os.path.dirname(q),exist_ok=True); open(q,'w',encoding='utf8').write(s)
    if n%2000==0: print(n,flush=True)
print('source chars before',tot,'after',kept,'local instances restored',nloc[0],'coercion instances kept',nloc[1])
