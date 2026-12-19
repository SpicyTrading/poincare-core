# Cut 5: per merged file, give the most-used long Mathlib names a short local notation.
import re,os,json,itertools
_C=None
def _load():
    global _C
    if _C: return _C
    root=set(); tail={}
    for l in open('/tmp/envdump2/consts.tsv',encoding='utf8'):
        n=l.rsplit('\t',1)[0]
        if '.' not in n: root.add(n)
        else:
            t=n.rsplit('.',1)[1]; tail[t]=tail.get(t,0)+1
    ok={t for t in root if len(t)>=8 and t[0].isupper() and t not in tail and re.fullmatch(r"[A-Za-z][A-Za-z0-9]*",t)}
    # names whose type has an optional or auto argument would get it filled in early when written as a notation
    ok-=set(w for w in open('/home/user/mb/notate_exclude.txt').read().split() if ':' not in w)
    _C=ok; return ok
SKIP=re.compile(r'^\s*(?:open|export|namespace|end|section|attribute|universe|import|set_option|deriving|local notation|notation|@\[)|"|\b(?:simp\w*|dsimp\w*|unfold\w*|delta|rw|rwa|erw|rewrite|nth_rewrite|nth_rw|conv|norm_\w+|push_cast|field_simp|aesop|fun_prop|gcongr|continuity|measurability|positivity|decide|omega|infer_instance|using|show|exact\?|apply\?)\b')
LETSKIP=re.compile(r'\b(?:let|letI|haveI)\b')
# files already checked by Lean with short names on let lines keep them (notate_letok.txt); other files leave let lines alone
LETOK=set(open('/home/user/mb/notate_letok.txt').read().split())
# files already checked by Lean before the change rule keep short names on change lines (notate_checked2.txt)
CHK2=set(open('/home/user/mb/notate_checked2.txt').read().split())
CHGSKIP=re.compile(r'\bchange\b')
TACOPEN=re.compile(r'\b(?:simp\w*|dsimp\w*|unfold\w*|rw|rwa|erw|rewrite|nth_rewrite|nth_rw|norm_\w+|push_cast|field_simp|aesop|fun_prop|delta)\b')
def _skips(lines,gid=None):
    """lines to leave alone: SKIP lines and the continuation lines of a tactic's bracket list"""
    out=[]; depth=0
    for ln in lines:
        if depth>0:
            out.append(True); depth+=ln.count('[')-ln.count(']'); depth=max(depth,0); continue
        sk=bool(SKIP.search(ln)) or (str(gid) not in CHK2 and bool(CHGSKIP.search(ln))); out.append(sk)
        if sk and TACOPEN.search(ln):
            d=ln.count('[')-ln.count(']')
            if d>0: depth=d
    # a declaration whose statement uses let/letI keeps its whole statement in full names (Lean lost track of a
    # local variable there with short names); files already checked keep theirs (notate_letok.txt)
    if str(gid) not in LETOK:
        i=0; n=len(lines)
        while i<n:
            if re.match(r"(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|instance)\b",lines[i]):
                e=i+1
                while e<n and (lines[e][:1] in (' ','\t') or not lines[e].strip()): e+=1   # end of the declaration block
                h=i
                while h<e and not re.search(r':=\s*(?:by)?\s*$',lines[h]): h+=1           # end of its statement
                if any(LETSKIP.search(l) for l in lines[i:min(h+1,e)]):
                    for k in range(i,e): out[k]=True
                i=e
            else: i+=1
    return out
TOKC=r"[\w'!?₀-₉ₐ-ₜᵢ-ᵪⱼ.@]"
def candidates(t,gid=None):
    if str(gid)+':*' in open('/home/user/mb/notate_exclude.txt').read().split(): return {}
    ok=_load()-{w.split(':')[1] for w in open('/home/user/mb/notate_exclude.txt').read().split() if w.startswith(str(gid)+':')}; cnt={}
    L=t.split('\n')
    for ln,sk in zip(L,_skips(L,gid)):
        if sk: continue
        for m in re.finditer(r"(?<!"+TOKC+r")([A-Z][A-Za-z0-9]{7,})(?![\w'!?.₀-₉])(?!\s*\(\s*[\w'₀-₉]+\s*:=)",ln):
            w=m.group(1)
            if w in ok: cnt[w]=cnt.get(w,0)+1
    return cnt
def gen():
    for a in 'QJKVWXYZ':
        for b in 'abcdefghijklmnopqrstuvwxyz':
            yield a+b
    for a in 'QJKVWXYZ':
        for b,c in itertools.product('abcdefghijklmnopqrstuvwxyz',repeat=2): yield a+b+c
def notate(t, used_global, gid=None):
    cnt=candidates(t,gid)
    toks=set(re.findall(r"[A-Za-z_][A-Za-z0-9_'!?]*",t))|used_global
    g=gen(); pick=[]
    for w,c in sorted(cnt.items(),key=lambda x:-x[1]*len(x[0])):
        while True:
            s=next(g)
            if s not in toks: break
        line='local notation:max "'+s+'" => '+w+'\n'
        if c*(len(w)-len(s)) > len(line)+20: pick.append((w,s,line)); toks.add(s)
        else: break
    if not pick: return t,0
    M={w:s for w,s,_ in pick}
    rx=re.compile(r"(?<!"+TOKC+r")("+'|'.join(map(re.escape,M))+r")(?![\w'!?.₀-₉])(?!\s*\(\s*[\w'₀-₉]+\s*:=)")
    out=[]
    L=t.split('\n')
    for ln,sk in zip(L,_skips(L,gid)):
        out.append(ln if sk else rx.sub(lambda m:M[m.group(1)],ln))
    body='\n'.join(out)
    # put the notation lines after the imports
    ls=body.split('\n'); k=0
    while k<len(ls) and ls[k].startswith('import '): k+=1
    hdr=''.join(l for _,_,l in pick)
    return '\n'.join(ls[:k])+('\n' if k else '')+hdr+'\n'.join(ls[k:]),len(pick)
if __name__=='__main__':
    import sys
    d=sys.argv[1]; before=after=0; npk=0
    for f in sorted(os.listdir(d)):
        t=open(os.path.join(d,f),encoding='utf8').read(); n,k=notate(t,set())
        before+=len(t.encode()); after+=len(n.encode()); npk+=k
    print('notation saves MB %.2f, notations %d'%((before-after)/1e6,npk))
