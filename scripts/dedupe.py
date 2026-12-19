# cut 4: a theorem whose statement and proof repeat, word for word, a theorem already visible to it
# becomes `alias B := _root_.A`.
import re, collections
_TOP=re.compile(r'^(?=\S)',re.M)
_NS=re.compile(r'^(namespace\s+(\S+)|(?:noncomputable\s+)?section(?:\s+\S+)?|mutual|end(?:\s+(\S+))?)\s*$')
_VAR=re.compile(r'^variable\b(.*(?:\n[ \t]+.*)*)',re.M)
_BIND=re.compile(r'[({\[⦃]\s*([^:(){}\[\]⦃⦄]*?)\s*:')
def _blocks(s):
    starts=[m.start() for m in _TOP.finditer(s)]+[len(s)]
    st=[]; out=[]
    for i in range(len(starts)-1):
        a,b=starts[i],starts[i+1]; blk=s[a:b]; first=blk.split('\n',1)[0]
        m=_NS.match(first)
        if m:
            t=m.group(1)
            if t.startswith('namespace'): st.append(m.group(2).split('.'))
            elif t.startswith('end'):
                k=len(m.group(3).split('.')) if m.group(3) else 1
                while k>0 and st: k-=max(1,len(st.pop()))
            else: st.append([] if t!='mutual' else None)
            continue
        if any(p is None for p in st): continue
        mm=re.match(r"theorem\s+([^\s:({\[⦃]+)",blk)
        if mm: out.append((a,b,mm.group(1),'.'.join(c for p in st for c in p),blk[mm.end():].rstrip()))
    return out
def dedupe(mods,mask,idx,minlen=60):
    vars_={m:set(w for v in _VAR.findall(s) for g in _BIND.findall(v) for w in g.split()) for m,s in mods.items()}
    seen=collections.defaultdict(list); plan=collections.defaultdict(list); saved=0; n=0
    order=sorted(mods,key=lambda m:bin(mask[m]).count('1'))
    blocks={m:_blocks(mods[m]) for m in mods}
    for m in order:
        for (a,b,name,ns,key) in blocks[m]:
            if len(key)<minlen: continue
            toks=set(re.findall(r"[\w']+",key))
            tgt=None
            for (m1,full,vs) in seen[key]:
                if (m1==m or mask[m]>>idx[m1]&1) and not (toks&vs) and not (toks&vars_[m]):
                    tgt=full; break
            if tgt:
                line='alias '+name+' := _root_.'+tgt+'\n'
                plan[m].append((a,b,line)); saved+=(b-a)-len(line); n+=1
            else:
                seen[key].append((m,(ns+'.' if ns else '')+name,vars_[m]))
    for m,ps in plan.items():
        s=mods[m]
        for a,b,line in sorted(ps,reverse=True): s=s[:a]+line+s[b:]
        mods[m]=s
    return n,saved
