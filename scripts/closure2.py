# Closure with full proof data plus @[simp]-style lemmas of kept modules (rfl simp lemmas leave no trace in proof terms).
import sys, json, os, re
DEPS=sys.argv[1]; ROOT=sys.argv[2]; OUTJ=sys.argv[3]
sys.argv=[sys.argv[0],DEPS,'/dev/null',ROOT]
src=open('/home/user/prune/prune.py').read()
cut=src.index('# expand dropped library imports')
exec(compile(src[:cut],'prune_head','exec'))
print('base decls',len(needdecl),flush=True)
SIMPA=re.compile(r'^(?:/--.*?-/\s*)?@\[([^\]]*)\]',re.S)
ATTRL=re.compile(r'^\s*attribute\s*\[([^\]]*)\]\s*([^\n]*)',re.M)
INST=re.compile(r'^(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|scoped|local)\s+)*instance\b',re.S)
KW=re.compile(r'\b(simp|norm_cast|push_cast|simps)\b')
THM=set()
for l in open(DEPS):
    f=l.split('\t',3)
    if f[2]=='thm': THM.add(f[1])
checked2=set(); added=0
while True:
    extra=[]
    for m in sorted({mm for mm,_ in needdecl}):
        if m in checked2: continue
        checked2.add(m); L=srcof(m); text='\n'.join(L)
        attrnames=set()
        for a,rest in ATTRL.findall(text):
            if KW.search(a): attrnames.update(rest.split())
        for d,r in decls[m].items():
            if (m,d) in needdecl: continue
            head='\n'.join(L[r[0]:min(r[2]+1,r[0]+12)])[r[1]:]
            mm=SIMPA.match(head)
            short=d.split('.')[-1]
            if (mm and KW.search(mm.group(1))) or short in attrnames or d in attrnames or (INST.match(head) and any(g in THM for g in owned[(m,d)])):
                extra.extend(owned[(m,d)]); added+=1
    if not extra: break
    close(extra)
needmods=sorted({owner[c][0] for c in need})
print('simp-style decls added',added,'needed constants',len(need),'decls',len(needdecl),'modules',len(needmods),flush=True)
json.dump({'need':sorted(need),'modules':needmods,'needdecl':sorted(map(list,needdecl))},open(OUTJ,'w'))
