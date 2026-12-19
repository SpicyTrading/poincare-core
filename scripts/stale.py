# remove oleans built before one of their imports' oleans (so the build redoes them in order)
import re,os,sys
d='/home/user/mb/merged/Z'; b='/home/user/mb/build/Z'; deps={}
for f in os.listdir(d):
    deps[f[:-5]]=re.findall(r'^import Z\.(g\d+)',open(os.path.join(d,f)).read(),re.M)
def mt(g):
    p=f'{b}/{g}.olean'; return os.path.getmtime(p) if os.path.exists(p) else None
order=sorted(deps,key=lambda g:int(g[1:]))
stale=set()
changed=True
while changed:
    changed=False
    for g in deps:
        if g in stale or mt(g) is None: continue
        if any(x in stale or mt(x) is None or mt(x)>mt(g) for x in deps[g]): stale.add(g); changed=True
print('stale',sorted(stale,key=lambda g:int(g[1:])))
if len(sys.argv)>1:
    for g in stale:
        for e in ('.olean','.ilean'):
            p=f'{b}/{g}{e}'
            if os.path.exists(p): os.remove(p)
