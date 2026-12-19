# Minify one library module: rename the module's own theorem/def names (by ilean positions),
# rename proof-local names per declaration, strip comments, blank lines and trailing spaces.
import os, json, re, sys
root='/home/user/src/pc'; ilb=root+'/.lake/build/lib/lean'
ID=r"[A-Za-z_Ͱ-κμ-Ͽ][A-Za-z0-9_'!?₀-ₜͰ-Ͽ]*"
TOK=re.compile(ID)
KW=set('''fun by have show from at with do then else if let in match end where this rfl
 intro intros rintro obtain rcases cases induction case next simp rw exact apply refine use constructor
 exists calc conv ext funext set generalize by_cases by_contra choose filter_upwards rename_i at
 theorem lemma def instance structure class abbrev namespace section open variable private protected
 noncomputable fun_prop gcongr positivity linarith nlinarith omega ring norm_num aesop decide trivial
 true false True False Type Prop Sort sorry using only to on as hiding renaming deriving mutual
 termination_by decreasing_by all_goals any_goals first try repeat skip assumption contradiction
 exfalso left right specialize subst unfold field_simp push_neg congr symm trans infer_instance'''.split())
def u16_to_idx(line,c):
    i=0;n=0
    while n<c and i<len(line):
        n+=2 if ord(line[i])>0xffff else 1; i+=1
    return i
def base36(k):
    s='';a='abcdefghijklmnopqrstuvwxyz0123456789'
    while True:
        s=a[k%36]+s;k//=36
        if k==0:break
    return s
def own_renames(m,L,il,taken):
    """Positional renames for theorems/defs defined here. Returns list of (line,start,end,new)."""
    refs=il['references']; byname={}
    for k,v in refs.items():
        kk=json.loads(k)
        if 'c' in kk: byname[kk['c']['n']]=(kk['c']['m'],v)
    cand=[]
    for n,(mm,v) in byname.items():
        if mm!=m or not v.get('definition'): continue
        last=n.rsplit('.',1)[-1]
        if last.startswith('_') or last in ('mk','rec','casesOn','recOn','noConfusion') or last.startswith('inst'): continue
        if not TOK.fullmatch(last): continue
        d=v['definition']
        if d[0]!=d[2]: continue
        line=L[d[0]]; s,e=u16_to_idx(line,d[1]),u16_to_idx(line,d[3])
        head=line[:s]
        if not re.search(r'\b(theorem|lemma|def|abbrev)\s+$',head): continue
        if not line[s:e].endswith(last): continue
        cand.append(n)
    cs=set(cand); out=[]; k=0
    for n in cand:
        # skip if some other constant is named under this one (eq lemmas, fields, auxiliary decls)
        if any(o.startswith(n+'.') and o not in cs for o in byname): continue
        last=n.rsplit('.',1)[-1]; v=byname[n][1]; spots=[]
        ok=True
        for u in [v['definition']]+list(v.get('usages') or []):
            if u[0]!=u[2]: ok=False;break
            line=L[u[0]]; s,e=u16_to_idx(line,u[1]),u16_to_idx(line,u[3])
            if not line[s:e].endswith(last): ok=False;break
            spots.append((u[0],e-len(last),e))
        if not ok: continue
        while True:
            new='z'+base36(k); k+=1
            if new not in taken: break
        out+=[(a,b,c,new) for a,b,c in spots]
    return out
DECLKW=re.compile(r'(?:@\[|(?:private|protected|noncomputable|partial|unsafe|nonrec|theorem|lemma|def|abbrev|instance|structure|class|inductive|irreducible_def|opaque|axiom|example)\b)')
def strip_comments(s):
    out=[];i=0;n=len(s)
    while i<n:
        c=s[i]
        if s.startswith('/-',i):
            ls=s.rfind('\n',0,i)+1; col=i-ls if s[ls:i].strip()=='' and s.startswith('/--',i) else -1
            d=1;i+=2
            while i<n and d:
                if s.startswith('/-',i): d+=1;i+=2
                elif s.startswith('-/',i): d-=1;i+=2
                else:
                    if s[i]=='\n': out.append('\n')
                    i+=1
            if col>=0:
                j=i
                while j<n and s[j] in ' \t\n': j+=1
                ls2=s.rfind('\n',0,j)+1
                if ls2>i-1 and j-ls2>col and DECLKW.match(s,j):
                    out.append(s[i:ls2].replace(' ','').replace('\t',''))
                    out.append(' '*col); i=j
            continue
        if s.startswith('--',i):
            while i<n and s[i]!='\n': i+=1
            continue
        if c=='"':
            j=i+1
            while j<n and s[j]!='"':
                j+=2 if s[j]=='\\' else 1
            out.append(s[i:j+1]);i=j+1;continue
        out.append(c);i+=1
    return ''.join(out)
BIND=[re.compile(p) for p in [
 r'(?<![.\w])(?:intro|rintro|rename_i|ext|funext|choose)[ \t]+([^\n;:=]*)',
 r'(?<![.\w])(?:obtain|rcases|rintro)[ \t]+[^\n]*?⟨([^\n]*?)⟩',
 r'(?<![.\w])with[ \t]+([^\n]*)',
 r'(?<![.\w])(?:have|let|set|obtain|by_contra!?|by_cases|generalize)[ \t]+('+ID+')',
 r'(?<![.\w])(?:fun|∀|∃|∃!|∑|∏|⋃|⋂|λ)[ \t]*([^\n=↦,:]*)',
 r'(?<![.\w])case[ \t]+\S+[ \t]+([^\n=]*)=>',
 r'\|[ \t]*\S+[ \t]+([^\n=|]*)=>',
]]
def rename_locals(body,sig):
    names=set()
    for p in BIND:
        for mt in p.finditer(body):
            for t in TOK.findall(mt.group(1)):
                names.add(t)
    sigtok=set(TOK.findall(sig)); alltok=set(TOK.findall(body))|sigtok
    names={x for x in names if len(x)>1 and x not in KW and x not in sigtok}
    if not names: return body
    pool=[]; k=0
    while len(pool)<len(names):
        c=base36(k) if k<26 else 'v'+base36(k-26); k+=1
        if c[0].isalpha() and c not in alltok and c not in KW: pool.append(c)
    mp=dict(zip(sorted(names,key=lambda x:-body.count(x)),pool))
    def sub(mt):
        t=mt.group(0); s=mt.start()
        if t not in mp: return t
        pre=body[:s].rstrip(' ')
        if body[s-1:s] in ('.','?','@') : return t
        if pre.endswith('(') and re.match(r'\s*:=',body[mt.end():]): return t   # named argument
        if re.search(r'\bcase\s*$',body[:s]): return t
        return mp[t]
    return TOK.sub(sub,body)
def split_sig(txt):
    d=0
    for i,c in enumerate(txt):
        if c in '([{⟨': d+=1
        elif c in ')]}⟩': d-=1
        elif d==0 and txt.startswith(':=',i): return i
        elif d==0 and re.match(r'\s(where|\|)\s',txt[i:i+7]) : return i
    return None
def minify(m,do_own=True,do_local=True):
    path=os.path.join(root,*m.split('.'))+'.lean'
    src=open(path,encoding='utf8').read(); L=src.split('\n')
    il=json.load(open(os.path.join(ilb,*m.split('.'))+'.ilean'))
    taken=set(TOK.findall(src))
    if do_own:
        ed=own_renames(m,L,il,taken)
        for a,b,c,new in sorted(ed,key=lambda x:(x[0],-x[1])):
            L[a]=L[a][:b]+new+L[a][c:]
    if do_local:
        # decl ranges (line,col u16 approx: use start/end lines only)
        rs=sorted((r[0],r[2]) for r in il['decls'].values())
        done=set()
        for a,b in rs:
            if a in done: continue
            seg='\n'.join(L[a:b+1]); cut=split_sig(seg)
            if cut is None: continue
            new=seg[:cut]+rename_locals(seg[cut:],seg[:cut])
            nl=new.split('\n')
            if len(nl)!=b-a+1: continue
            L[a:b+1]=nl; done.update(range(a,b+1))
    s=strip_comments('\n'.join(L))
    return '\n'.join(x.rstrip() for x in s.split('\n') if x.strip())+'\n'
if __name__=='__main__':
    m=sys.argv[1]; sys.stdout.write(minify(m, 'noown' not in sys.argv, 'nolocal' not in sys.argv))
