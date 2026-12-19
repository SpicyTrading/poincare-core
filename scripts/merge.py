# Merge minified modules into level-ordered group files with section wrappers.
import os, re, json, collections, sys
MIN=os.environ.get('MB_MIN','/home/user/mb/min'); OUT=os.environ.get('MB_OUT','/home/user/mb/merged'); ilb='/home/user/src/pc/.lake/build/lib/lean'
CAP=int(sys.argv[1]) if len(sys.argv)>1 else 420000; CPUCAP=900
CLOSURE=sys.argv[2] if len(sys.argv)>2 else '/tmp/closure_top5.json'
mods={}
for dp,_,fs in os.walk(MIN):
    for f in fs:
        if f.endswith('.lean') and f!='ZAlias.lean':
            p=os.path.join(dp,f); mods[os.path.relpath(p,MIN)[:-5].replace('/','.')]=open(p,encoding='utf8').read()
IMP=re.compile(r'^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.]+)\s*$',re.M)
SYNTHX=re.compile(r'(synthInstance\.maxHeartbeats\s+)(\d+)')
def scale_synth(s): return SYNTHX.sub(lambda m: m.group(1)+str(int(m.group(2))*4), s)
def demodule(s):
    if not re.search(r'^module\s*$',s,re.M): return s
    s=re.sub(r'^module\s*\n','',s,flags=re.M)
    s=re.sub(r'^(?:@\[expose\]\s*)?public section',r'section',s,flags=re.M)
    s=re.sub(r'^(\s*)(?:public|meta)\s+import',r'\1import',s,flags=re.M)
    s=re.sub(r'^(\s*(?:@\[[^\]]*\]\s*)?)(?:public|meta)\s+(?=(?:noncomputable\s+|protected\s+|private\s+)*(?:def|theorem|lemma|structure|class|instance|abbrev|inductive)\b)',r'\1',s,flags=re.M)
    s=s.replace('@[expose] ','')
    return s
mods={m:scale_synth(demodule(s)) for m,s in mods.items()}
imps={m:IMP.findall(s) for m,s in mods.items()}
lib=lambda x: x in mods
cpu=collections.defaultdict(lambda:5.0)
for l in open('/home/user/build/times.tsv'):
    f=l.split('\t')
    if len(f)>3 and float(f[3])>0: cpu[f[0]]=float(f[3])
level={}
sys.setrecursionlimit(100000)
def lv(m):
    if m not in level:
        level[m]=0
        level[m]=1+max([lv(x) for x in imps[m] if lib(x)],default=-1)
    return level[m]
for m in mods: lv(m)
# private / all decl names per module (original names; renaming is one-to-one)
priv={}; alln={}
for m in mods:
    D=json.load(open(os.path.join(ilb,*m.split('.'))+'.ilean'))['decls']
    names=set(); pv=set()
    for d in D:
        if d.startswith('_private.'):
            n=d.split('.0.',1)[1] if '.0.' in d else d; pv.add(n); names.add(n)
        else: names.add(d)
    priv[m]=pv; alln[m]=names
# --- namespace environments, to keep each `open` resolving as it did before merging ---
mp=json.load(open('/home/user/mb/namemap.json'))['map']
def mn(name): return '.'.join(mp.get(c,c) for c in name.split('.'))
idx={m:i for i,m in enumerate(sorted(mods))}
nsmods=collections.defaultdict(int)   # minified namespace -> bitmask of modules declaring under it
for m in mods:
    b=1<<idx[m]
    for d in alln[m]:
        ps=mn(d).split('.')
        for k in range(1,len(ps)): nsmods['.'.join(ps[:k])]|=b
# a `namespace X` command registers X even when it only holds exports or notation
_NSL=re.compile(r'^(namespace\s+(\S+)|(?:noncomputable\s+)?section(?:\s+\S+)?|mutual|end(?:\s+(\S+))?)\s*$',re.M)
for m in mods:
    b=1<<idx[m]; st=[]
    for mm in _NSL.finditer(mods[m]):
        t=mm.group(1)
        if t.startswith('namespace'):
            st.append(mm.group(2).split('.')); full=[c for p in st for c in p]
            for k in range(1,len(full)+1): nsmods['.'.join(full[:k])]|=b
        elif t.startswith('end'):
            k=len(mm.group(3).split('.')) if mm.group(3) else 1
            while k>0 and st: k-=max(1,len(st.pop()))
        elif t=='mutual': st.append([])
        else: st.append([])
mask={}
for m in sorted(mods,key=lambda x:level[x]):
    v=1<<idx[m]
    for x in imps[m]:
        if lib(x): v|=mask[x]
    mask[m]=v
OPEN=re.compile(r'^(\s*open\s+(?:scoped\s+)?)([^\n]*?)(\s+in)?\s*$')
nfix=0
def fix_opens(m,s):
    global nfix
    out=[]; stack=[]
    for ln in s.split('\n'):
        mm=SCOPE0.match(ln)
        if mm:
            if ln.startswith('end'):
                if stack: stack.pop()
            elif ln.startswith('namespace'): stack.append(mm.group(2).split('.'))
            else: stack.append([])
        om=OPEN.match(ln)
        if om and not re.search(r'[(]|hiding|renaming|private',om.group(2)):
            cur=[c for part in stack for c in part]; args=om.group(2).split(); new=[]
            for X in args:
                if X.startswith('_root_.'): new.append(X); continue
                cands=['.'.join(cur[:k]+[X]) for k in range(len(cur),0,-1)]
                glob=[c for c in cands if c in nsmods]
                if not glob: new.append(X); continue
                orig=next((c for c in cands if nsmods.get(c,0)&mask[m]),None)
                if orig is None: orig=X
                if orig!=glob[0] or orig==X: new.append('_root_.'+orig); nfix+=1
                else: new.append(X)
            ln=om.group(1)+' '.join(new)+(om.group(3) or '')
        out.append(ln)
    return '\n'.join(out)
DHEAD=re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque)\s+([^\s:({\[]+)")
SCOPE0=re.compile(r'^(namespace\s+(\S+)|(?:noncomputable\s+)?section(?:\s+(\S+))?|mutual|end(?:\s+(\S+))?)\s*$')
mods={m:fix_opens(m,s) for m,s in mods.items()}
print('opens pinned to their original namespace',nfix,flush=True)
bylevel=collections.defaultdict(list)
for m in mods: bylevel[level[m]].append(m)
groups=[]; gof={}
if os.environ.get('MB_GOF'):
    FZ=json.load(open(os.environ['MB_GOF']))['groups']
    for gid in sorted(FZ,key=lambda g:int(g.split('g')[-1])):
        ms=[m for m in FZ[gid]['members'] if m in mods]
        groups.append((gid,ms,FZ[gid]['level']))
        for m in ms: gof[m]=gid
    new=[m for m in mods if m not in gof]
    assert not new, ('modules not in frozen layout',new[:5])
    for gid,ms,L in groups:
        for m in ms: assert level[m]<=L or True
    bylevel={}
for L in sorted(bylevel):
    bins=[]
    for m in sorted(bylevel[L]):
        sz=len(mods[m].encode()); c=max(cpu[m]-3.0,0.5)
        placed=False
        for b in bins[-3:]:
            if b['sz']+sz<=CAP and b['cpu']+c<=CPUCAP and not (priv[m]&b['names']) and not (alln[m]&b['priv']):
                b['ms'].append(m); b['sz']+=sz; b['cpu']+=c; b['names']|=alln[m]; b['priv']|=priv[m]; placed=True; break
        if not placed: bins.append({'ms':[m],'sz':sz,'cpu':c,'names':set(alln[m]),'priv':set(priv[m])})
    for b in bins:
        gid='Z.g%d'%len(groups); groups.append((gid,b['ms'],L))
        for m in b['ms']: gof[m]=gid
SCOPE=re.compile(r'^(namespace\s+(\S+)|(?:noncomputable\s+)?section(?:\s+(\S+))?|mutual|end(?:\s+(\S+))?)\s*$')
DANGIN=re.compile(r'^(?:omit|include|variable|set_option|open)\b.*\bin\s*$')
def drop_dangling_in(s):
    L=s.split('\n'); keep=[True]*len(L); nxt=None
    for i in range(len(L)-1,-1,-1):
        l=L[i]
        if not l.strip(): continue
        if DANGIN.match(l) and (nxt is None or SCOPE.match(nxt)): keep[i]=False; continue
        nxt=l
    return '\n'.join(l for l,k in zip(L,keep) if k)
def drop_dead_variables(s):
    L=s.split('\n'); out=[]; i=0
    while i<len(L):
        if L[i].startswith('variable'):
            j=i+1
            while j<len(L) and (L[j].startswith((' ','\t')) or not L[j].strip()): j+=1
            if j>=len(L) or re.match(r'end\b',L[j]): i=j; continue
        out.append(L[i]); i+=1
    return '\n'.join(out)
def wrap(s):
    s=drop_dead_variables(drop_dangling_in(s))
    body=[];stack=[]
    for ln in s.split('\n'):
        if IMP.match(ln): continue
        body.append(ln)
        mm=SCOPE.match(ln)
        if mm:
            if ln.startswith('end'):
                k=len(mm.group(4).split('.')) if mm.group(4) else 1
                for _ in range(k):
                    if stack: stack.pop()
            elif ln.startswith('namespace'): stack.extend('end '+c for c in mm.group(2).split('.'))
            elif ln.startswith('mutual') or not mm.group(3): stack.append('end')
            else: stack.extend('end '+c for c in mm.group(3).split('.'))
    close=list(reversed(stack))
    return 'section\n'+'\n'.join(x for x in body if x.strip())+'\n'+''.join(c+'\n' for c in close)+'end\n'  # the two default limits are set once per merged file

# --- pin identifiers that a merged import set would resolve differently (new namespace-level shadows) ---
IDC=r"[A-Za-z_α-κμ-ωΑ-ΟΡ΢Τ-Ωϊ-ϻἀ-῾℀-⅏\U0001d49c-\U0001d59f][A-Za-z_0-9'!?α-κμ-ωΑ-ΟΡ΢Τ-Ωϊ-ϻἀ-῾℀-⅏\U0001d49c-\U0001d59f₀-₉ₐ-ₜᵢ-ᵪⱼ]*"
TOK=re.compile(r"(?<![\w.'!?₀-₉ₐ-ₜᵢ-ᵪⱼ])("+IDC+r"(?:\."+IDC+r")*)")
mmods=[];mimps=[]
for l in open('/tmp/envdump2/mods.tsv'):
    f=l.rstrip('\n').split('\t'); mmods.append(f[0]); mimps.append(f[1:])
midx={n:i for i,n in enumerate(mmods)}
trans=[0]*len(mmods)
for i in range(len(mmods)):
    v=1<<i
    for x in mimps[i]:
        assert midx[x]<i
        v|=trans[midx[x]]
    trans[i]=v
mconst={}
for l in open('/tmp/envdump2/consts.tsv'):
    n,i=l.rstrip('\n').rsplit('\t',1); mconst[n]=int(i)
Oext={}
for m in sorted(mods,key=lambda x:level[x]):
    v=0
    for x in imps[m]:
        if lib(x): v|=Oext[x]
        elif x in midx: v|=trans[midx[x]]
    Oext[m]=v
gmembers={gid:ms for gid,ms,L in groups}
Gext={};Glib={}
for gid,ms,L in groups:
    e=0;b=0
    for m in ms:
        b|=1<<idx[m]
        for x in imps[m]:
            if lib(x):
                y=gof[x]
                if y!=gid: e|=Gext[y]; b|=Glib[y]
            elif x in midx: e|=trans[midx[x]]
    Gext[gid]=e;Glib[gid]=b
need=json.load(open(CLOSURE))['need']
cmod={}
for l in open('/home/user/deps2/deps.tsv'):
    a,b,_=l.split('\t',2); cmod[b]=a
libconst={}; libpriv={}; needset0=set(need)
for c in need:
    m=cmod.get(c)
    if m not in idx: continue
    if c.startswith('_private.') and '.0.' in c:
        c=mn(c.split('.0.',1)[1]); libpriv[c]=libpriv.get(c,0)|1<<idx[m]; continue
    c=mn(c); libconst[c]=libconst.get(c,0)|1<<idx[m]
TACW=set("""rfl trivial decide id congr ext constructor left right symm trans subst induction cases contradiction exfalso omega linarith
positivity norm_num simp simpa dsimp rw use refine exact apply intro intros aesop tauto abel group module field_simp gcongr bound fun_prop
continuity measurability infer_instance assumption done sorry skip change show calc have let obtain rcases rintro by_contra push_neg unfold
split injection exists existsi refl nlinarith polyrith norm_cast push_cast exact_mod_cast convert filter_upwards lift set specialize generalize
clear revert rename_i next all_goals any_goals first try repeat iterate case swap pick_goal on_goal mono interval_cases fin_cases nontriviality
ac_rfl choose peel wlog linear_combination at with fun this from in if then else match do return""".split())
DECLK=re.compile(r'(?:def|theorem|lemma|abbrev|instance|structure|class|inductive|opaque|axiom|irreducible_def|example)\s+$')
SKIPLINE=re.compile(r'^\s*(?:namespace|end|section|noncomputable\s+section|open|export|universe|import|set_option|attribute|mutual)\b')
nshadow=collections.Counter()
sys.path.insert(0,'/home/user/minify'); import minify as _mf
BRB=re.compile(r'[({⦃\[]\s*([^():{}⦃⦄\[\]]+?)\s*:(?!=)')
def binders(s):
    b=set()
    for x in BRB.findall(s): b.update(re.findall(IDC,x))
    for P in _mf.BIND:
        for x in P.findall(s):
            for y in (x if isinstance(x,tuple) else (x,)): b.update(re.findall(IDC,y))
    return b
NSP=set()
for _n in list(libconst)+list(mconst):
    _p=_n.split('.')
    for _k in range(1,len(_p)): NSP.add('.'.join(_p[:_k]))
TERMCONT=re.compile(r'(?::=|[(⟨,\[:∧∨↔→=≤≥+*/∘∪∩•∣]|=>|<\||\$|×ˢ)\s*$')
RALIAS=json.load(open('/home/user/mb/root_aliases.json'))
def fix_shadow(m,s,gid):
    om=mask[m]; oe=Oext[m]; gb=Glib[gid]; ge=Gext[gid]
    own=1<<idx[m]; seen=0
    for x in gmembers[gid]:
        seen|=1<<idx[x]
        if x==m: break
    def vis(n):
        b=libconst.get(n); p=libpriv.get(n,0)
        if b is not None or p:
            b=b or 0
            return (bool(b&om or p&own), bool(b&gb or p&seen))
        i=mconst.get(n)
        if i is not None: return (bool(oe>>i&1), bool(ge>>i&1))
        return (False,False)
    bound=binders(s)
    out=[]; stack=[]; opens=[[]]; dpre=[]; prevl=['']
    for ln in s.split('\n'):
        if ln[:1] and not ln[:1].isspace():
            dm=DHEAD.match(ln)
            dpre=[] if not dm or dm.group(2).startswith('_root_.') else dm.group(2).split('.')[:-1]
        mm=SCOPE0.match(ln)
        if mm:
            if ln.startswith('end'):
                k=len(mm.group(4).split('.')) if mm.group(4) else 1
                while k>0 and stack:
                    top=stack.pop(); opens.pop() if len(opens)>1 else None
                    k-=max(1,len(top))
            elif ln.startswith('namespace'): stack.append(mm.group(2).split('.')); opens.append([])
            else: stack.append([]); opens.append([])
            out.append(ln); continue
        o2=OPEN.match(ln)
        if o2 and not re.search(r'[(]|hiding|renaming|private|scoped',o2.group(0)):
            cur0=[c for part in stack for c in part]; ops0=[o for lv in opens for o in lv]
            for X in o2.group(2).split():
                if X.startswith('_root_.'): opens[-1].append(X[7:]); continue
                cands=['.'.join(cur0[:k]+[X]) for k in range(len(cur0),0,-1)]+[o+'.'+X for o in ops0]+[X]
                hit=[c for c in cands if c in NSP]
                opens[-1].extend(hit if hit else [X]); ops0.extend(hit if hit else [X])
            out.append(ln); continue
        if SKIPLINE.match(ln): out.append(ln); continue
        cur=[c for part in stack for c in part]+dpre; ops=[o for lv in opens for o in lv]
        def rep(mt):
            t=mt.group(1); st=mt.start(1)
            if t.startswith('_root_'): return t
            if t in bound: return t
            pre=ln[:st]
            if DECLK.search(pre): return t
            if '.' not in t and (t in TACW or (t[0].islower() and pre.strip()=='' and not TERMCONT.search(prevl[0]))): return t
            if re.match(r'\s*:=',ln[mt.end(1):]) and '.' not in t: return t
            levels=[['.'.join(cur[:k]+[t])] for k in range(len(cur),0,-1)]+[[t]+[o+'.'+t for o in ops]]
            V=[[(c,)+vis(c) for c in lvl] for lvl in levels]
            if '.' not in t and t in RALIAS: V[-1].append((RALIAS[t],True,True))
            ol=next((k for k,lvl in enumerate(V) if any(v[1] for v in lvl)),None)
            if ol is None: return t
            orig=[v[0] for v in V[ol] if v[1]]
            if len(orig)!=1 or (orig[0] in libpriv and orig[0] not in libconst): return t
            bad=any(v[2] and not v[1] for lvl in V[:ol+1] for v in lvl)
            if not bad: return t
            nshadow[orig[0]]+=1
            return '_root_.'+orig[0]
        out.append(TOK.sub(rep,ln))
        if ln.strip(): prevl[0]=ln
    return '\n'.join(out)
for gid,ms,L in groups:
    for m in ms: mods[m]=fix_shadow(m,mods[m],gid)
print('identifiers pinned against new shadows',sum(nshadow.values()),'distinct',len(nshadow),nshadow.most_common(12),flush=True)
# private names that clash with a public name now visible through the merged imports: rename them in their member
pubmod={}
for m2 in mods:
    for d in alln[m2]-priv[m2]: pubmod[d]=m2
nren=0
for gid,ms,L in groups:
    for m in ms:
        for p in priv[m]:
            q=pubmod.get(p)
            if q and q!=m and (Glib[gid]>>idx[q])&1:
                tok=mn(p).split('.')[-1]
                mods[m]=re.sub(r"(?<![\w'!?])"+re.escape(tok)+r"(?![\w'!?₀-₉ₐ-ₜ])",tok+'ₚ',mods[m]); nren+=1
print('private names renamed to avoid clashes',nren,flush=True)
# public names declared in two modules that end up visible together: rename the copy with fewer dependents
owners=collections.defaultdict(list)
AUXC=re.compile(r'^(_|inst|match_\d|proof_\d|eq_\d|eq_def$|sizeOf_spec$|injEq$|inj$|ctorIdx$|rec$|recOn$|casesOn$|noConfusion|below$|brecOn$|ibelow$|binductionOn$|mk$|elim$|congr_simp$|eq_unfold$|induct|fun_cases|mutual_induct)')
for l in open('/home/user/deps2/deps.tsv'):
    a,b,_=l.split('\t',2)
    if a in mods and b in needset0 and not b.startswith('_private.') and not any(AUXC.match(c) for c in b.split('.')[1:]) and a not in owners[b]:
        owners[b].append(a)
nd=0
DECLK0=re.compile(r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\s+$")
GMk={}
for _gid,_ms,_L in sorted(groups,key=lambda g:g[2]):
    _v=0
    for _y in _ms:
        _v|=mask[_y]|(1<<idx[_y])
        for _z in imps[_y]:
            if _z in gof and gof[_z]!=_gid and gof[_z] in GMk: _v|=GMk[gof[_z]]
    GMk[_gid]=_v
# what one member sees at its own position: its imports, imported groups, and the members before it in its group
VISX={}
for _gid,_ms,_L in groups:
    _imp=0
    for _y in _ms:
        for _z in imps[_y]:
            if _z in gof and gof[_z]!=_gid: _imp|=GMk[gof[_z]]
    _pre=0
    for _y in _ms:
        VISX[_y]=mask[_y]|_imp|_pre
        _pre|=mask[_y]|(1<<idx[_y])
import bisect
def _nsmap(src):
    # (offset, current namespace) at each namespace/end line
    out=[(0,'')]; st=[]; pos=0
    for ln in src.split('\n'):
        m=re.match(r'^\s*namespace\s+(\S+)',ln)
        if m: st.append(m.group(1).split('.')); out.append((pos,'.'.join(p for x in st for p in x)))
        else:
            m=re.match(r'^\s*(?:noncomputable\s+)?section\b',ln)
            if m: st.append([]); out.append((pos,'.'.join(p for x in st for p in x)))
            elif re.match(r'^\s*end\b',ln) and st: st.pop(); out.append((pos,'.'.join(p for x in st for p in x)))
        pos+=len(ln)+1
    return ([a for a,_ in out],[b for _,b in out])
def _nsat(nsl,p):
    i=bisect.bisect_right(nsl[0],p)-1
    return nsl[1][i]
for d,ow in owners.items():
    if len(ow)<2: continue
    # only copies that survived the trim can clash
    _tk=re.escape(mn(d).split('.')[-1])
    _DR=re.compile(r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|alias)\s+(?:[^\s(]*\.)?"+_tk+r"(?![\w'!?₀-₉ₐ-ₜ])")
    ow=[o for o in ow if _DR.search(mods[o])]
    if len(ow)<2: continue
    deps={o:[x for x in mods if mask[x]>>idx[o]&1] for o in ow}
    keep=max(ow,key=lambda o:len(deps[o]))
    for o in ow:
        if o==keep: continue
        tok=mn(d).split('.')[-1]; new_=tok+'₉₉'
        others=[c for c in libconst if c!=mn(d) and c.split('.')[-1]==tok]
        for x in deps[o]:
            if any(libconst[c]&mask[x] for c in others): print('  dup rename: other',tok,'visible in',x,flush=True)
            vis_o=any(libconst[c]&mask[x] for c in others)
            keepvis=bool(VISX[x]>>idx[keep]&1)
            nsp=set(mn(d).split('.')[:-1]); src=mods[x]
            _nsl=_nsmap(src); _dns=mn(d).rsplit('.',1)[0] if '.' in mn(d) else ''
            def _rn(q,src=src,vis_o=vis_o,nsp=nsp,new_=new_,keepvis=keepvis,_nsl=_nsl,_dns=_dns):
                before=src[:q.start()]
                # an unqualified declaration of the short name inside another namespace is a different constant
                if DECLK0.search(before[-60:]) and _nsat(_nsl,q.start())!=_dns: return q.group(0)
                # never rename the declaration of a different constant that shares the short name
                if before.endswith('.') and DECLK0.search(before[:len(before)-len(re.search(r"[^\s]*$",before).group(0))]):
                    seg=re.search(r"([^\s.()\[\]{}⟨⟩,]+)\.$",before)
                    if not seg or seg.group(1) not in nsp: return q.group(0)
                # field notation `v.tok` with another same-named constant visible: where the kept copy is visible, plain `tok` already means it
                if vis_o and keepvis and before.endswith('.'):
                    seg=re.search(r"([^\s.()\[\]{}⟨⟩,]+)\.$",before)
                    if not seg or seg.group(1) not in nsp: return q.group(0)
                return new_
            mods[x]=re.sub(r"(?<![\w'!?₀-₉])"+re.escape(tok)+r"(?![\w'!?₀-₉ₐ-ₜ])",_rn,src)
        nd+=1; print('  dup rename',d,'in',o,'and',len(deps[o])-1,'dependents',flush=True)
print('duplicate public names renamed',nd,flush=True)
# `export X (a)` inside namespace N makes N.a an alias of N.X.a; when another module declares a real N.a,
# the two clash once merged. In the exporter and its dependents, write the alias's target in full.
# what each merged group can see: its members, everything they import, and every group it imports (transitively)
GM={}
for gid,ms,L in sorted(groups,key=lambda g:g[2]):
    v=0
    for y in ms:
        v|=mask[y]|(1<<idx[y])
        for z in imps[y]:
            if z in gof and gof[z]!=gid and gof[z] in GM: v|=GM[gof[z]]
    GM[gid]=v
nex=0
DECLK=re.compile(r"(theorem|lemma|def|abbrev|instance|alias|structure|class|inductive|opaque|axiom)\s+$")
for m in sorted(mods):
    ns=[]; targets=[]
    for ln in mods[m].split('\n'):
        mm=re.match(r'^namespace\s+(\S+)',ln)
        if mm: ns.append(mm.group(1)); continue
        mm=re.match(r'^end\s+(\S+)',ln)
        if mm:
            if ns and ns[-1]==mm.group(1): ns.pop()
            continue
        mx=re.match(r'^export\s+(\S+)\s*\(([^)]*)\)',ln)
        if mx:
            cur='.'.join(ns)
            for a in mx.group(2).split():
                full=(cur+'.' if cur else '')+a
                if full in libconst and not (libconst[full]>>idx[m]&1):
                    targets.append((a,(cur+'.' if cur else '')+mx.group(1)+'.'+a,full))
    for a,tgt,full in targets:
        R=re.compile(r"(?<![\w'!?.₀-₉])"+re.escape(a)+r"(?![\w'!?₀-₉ₐ-ₜ])")
        # field notation `v.a` would find the real `full` where both are visible: call the alias target with v first
        RD=re.compile(r"(?<![\w'!?.₀-₉])([a-zA-Z_][\w']*)\."+re.escape(a)+r"(?![\w'!?₀-₉ₐ-ₜ])")
        for x in mods:
            if not (mask[x]>>idx[m]&1): continue
            both=bool(libconst[full]&GM[gof[x]])
            out=[]
            for ln in mods[x].split('\n'):
                if re.match(r'^\s*export\b',ln): out.append(ln); continue
                if both: ln=RD.sub(lambda q: (tgt if q.group(1) in full.split('.')[:-1] else q.group(0)) if (q.group(1) in full.split('.')[:-1] or q.group(1) in nsmods or q.group(1)[0]=='_') else '('+tgt+' '+q.group(1)+')', ln)
                out.append(R.sub(lambda q: q.group(0) if DECLK.search(ln[:q.start()]) else tgt, ln))
            mods[x]='\n'.join(out)
        nex+=1; print('  export clash',tgt,'from',m,flush=True)
print('export clashes written in full',nex,flush=True)
# two modules exporting the same alias N.a to different targets: once merged, `N.a` is ambiguous.
# Where a module originally saw only one of the exports, write that target in full.
EXA=collections.defaultdict(lambda: collections.defaultdict(set))   # alias -> target -> exporter modules
for m in mods:
    ns=[]; txt=re.sub(r'\n\s+(?=[(\w])',' ',mods[m])
    for ln in txt.split('\n'):
        mm=re.match(r'^namespace\s+(\S+)',ln)
        if mm: ns.append(mm.group(1)); continue
        mm=re.match(r'^end\s+(\S+)',ln)
        if mm:
            if ns and ns[-1]==mm.group(1): ns.pop()
            continue
        mx=re.match(r'^export\s+(\S+)\s*\(([^)]*)\)',ln)
        if mx:
            cur='.'.join(ns); src=mx.group(1)
            for a in mx.group(2).split():
                tg=src+'.'+a
                if not tg.startswith('PoincareMT.') and not tg.startswith('Poincare.') and cur and src.split('.')[0]==cur.split('.')[0]: pass
                EXA[(cur+'.' if cur else '')+a][tg].add(m)
nexa=0
for al,tg in EXA.items():
    if len(tg)<2: continue
    short=al.split('.')
    for x in mods:
        seen=[t for t,ms in tg.items() if any(mask[x]>>idx[e]&1 for e in ms)]
        if len(seen)!=1: continue
        t=seen[0]; new=mods[x]
        for k in range(len(short)-1):
            q='.'.join(short[k:])
            new=re.sub(r"(?<![\w'!?.₀-₉])"+re.escape(q)+r"(?![\w'!?₀-₉ₐ-ₜ])",'_root_.'+t,new)
        if new!=mods[x]: mods[x]=new; nexa+=1
print('alias clashes resolved in modules',nexa,flush=True)
# instances whose explicit arguments the conclusion does not fix (they match every type): erase them file-wide, re-add for members that imported them
DANG=[l.rstrip('\n').split('\t')[:2] for l in open('/tmp/uni/U.out') if '\t' in l]
needset=set(need); nerase=0; nre=0
gtop={}; mpost=collections.defaultdict(str); mpre=collections.defaultdict(str)
_PLC=re.compile(r"(Manifold\.pathELength_comp_of_(?:mono|anti)toneOn \(I := [^()]*(?:\([^()]*\))?[^()]*\))(?! \(M :=)")
_RBL=re.compile(r"let : Bundle\.RiemannianBundle\s*\(TangentSpace \([^()]*\) : (.+?) → Type _\)", re.S)
def _pathM(t):
    out=[]; last=0
    for m in _PLC.finditer(t):
        win=t[max(0,m.start()-1500):m.start()]
        ls=list(_RBL.finditer(win))
        if not ls: continue
        lst=win.rfind('\n',0,ls[-1].start())+1; ind=len(win[lst:ls[-1].start()])
        if any(l.strip() and len(l)-len(l.lstrip())<ind for l in win[ls[-1].end():].split('\n')[1:]): continue
        out.append(t[last:m.end()]+' (M := '+ls[-1].group(1).strip()+')'); last=m.end()
    out.append(t[last:]); return ''.join(out)
sys.path.insert(0,'/home/user/mb'); from notate import notate as _notate
NOREADD=set(json.load(open('/home/user/mb/noreadd.json'))) if os.path.exists('/home/user/mb/noreadd.json') else set()
for gid,ms,L in groups:
    ext=0
    for m in ms:
        for x in imps[m]:
            if lib(x) and gof[x]!=gid: ext|=Glib[gof[x]]
    top=''
    live=[]
    for M,N in DANG:
        if M not in idx or N not in needset: continue
        if ext>>idx[M]&1: top+=' '+mn(N); live.append((M,N)); nerase+=1
    for m in ms:
        add=[N for M,N in live if mask[m]>>idx[M]&1]
        if m in NOREADD: add=[]
        if add: mpre[m]='attribute [local instance] '+' '.join(mn(N) for N in add)+'\n'; nre+=len(add)
        own=[(M,N) for M,N in DANG if M==m and N in needset]
        if own:
            mpost[m]='attribute [-instance] '+' '.join(mn(N) for M,N in own)+'\n'; live+=own; nerase+=len(own)
    gtop[gid]=('attribute [-instance]'+top+'\n') if top else ''
print('dangling instances erased',nerase,'re-added locally',nre,flush=True)
from dedupe import dedupe as _dedupe
_dn,_ds=_dedupe(mods,mask,idx); print('cut 4: duplicate theorems made aliases',_dn,'bytes saved',_ds,flush=True)
OPTDEF=[('set_option autoImplicit false','set_option autoImplicit true'),('set_option backward.isDefEq.respectTransparency false','set_option backward.isDefEq.respectTransparency true')]
def _pre(w):
    hs=set()
    for ln in w.split('\n')[1:]:
        if re.match(r'set_option \S+ \S+$',ln): hs.add(ln)
        elif re.match(r'(?:open|namespace|section|noncomputable section|universe|variable|attribute)\b',ln) or not ln.strip(): continue
        else: break
    return hs
os.makedirs(OUT+'/Z',exist_ok=True); tot=0; meta={}
for gid,ms,L in groups:
    ext=[];gi=[]
    for m in ms:
        for x in imps[m]:
            if lib(x):
                y=gof[x]
                if y!=gid and y not in gi: gi.append(y)
            elif x not in ext: ext.append(x)
    W=[wrap(mpre[m]+mods[m]) for m in ms]
    # an option line that every member module sets before its first declaration is set once for the whole file
    hoist=None
    for w in W:
        hs=[]
        for ln in w.split('\n')[1:]:
            if re.match(r'set_option \S+ \S+$',ln): hs.append(ln)
            elif re.match(r'(?:open|namespace|section|noncomputable section|universe|variable|attribute)\b',ln) or not ln.strip(): continue
            else: break
        hoist=set(hs) if hoist is None else hoist&set(hs)
    hoist=sorted(hoist or [])
    if hoist:
        for h in hoist: W=[re.sub('(?m)^'+re.escape(h)+'\n','',w,count=1) for w in W]
    # cut 2: an off-by-default option that most member modules set is set once for the file; the few modules
    # that did not set it get the default back inside their own section
    for h,dflt in OPTDEF:
        if h in hoist: continue
        has=[h in _pre(w) for w in W]
        if sum(has)-(len(W)-sum(has))>1:
            W=[re.sub('(?m)^'+re.escape(h)+'\n','',w,count=1) if f else 'section\n'+dflt+'\n'+w[len('section\n'):] for w,f in zip(W,has)]
            hoist.append(h)
    t=''.join('import '+x+'\n' for x in ext+gi)+'set_option synthInstance.maxHeartbeats 200000\nset_option maxHeartbeats 1000000\n'+''.join(h+'\n' for h in hoist)+gtop[gid]+''.join(W[i]+mpost[m] for i,m in enumerate(ms))
    t=_pathM(t)  # give pathELength_comp lemmas the manifold from the RiemannianBundle let just above, so its norm instances are chosen with M known
    t=re.sub(r'([≤<])m',r'\1 m',t)  # Mathlib's matroid-minor tokens ≤m and <m would swallow a following m
    t=re.sub(r"Finset\.antidiagonal(?![\w.'])",'Finset.HasAntidiagonal.antidiagonal',t); t=re.sub(r"Finset\.mem_antidiagonal(?![\w'])",'Finset.HasAntidiagonal.mem_antidiagonal',t)  # Mathlib's Finset.antidiagonal (IsPWO version) shadows the HasAntidiagonal export once MulAntidiagonal is imported
    t,_k=_notate(t,set(),gid)  # cut 5: short local notations for the most-used long Mathlib names
    open(OUT+'/'+gid.replace('.','/')+'.lean','w',encoding='utf8').write(t); tot+=len(t.encode())
    meta[gid]={'members':ms,'level':L,'bytes':len(t.encode())}

json.dump({'groups':meta,'gof':gof},open('/home/user/mb/groups.json','w'))
sizes=sorted(v['bytes'] for v in meta.values())
print('groups',len(groups),'levels',len(bylevel),'bytes',tot,'max',sizes[-1],'median',sizes[len(sizes)//2])
