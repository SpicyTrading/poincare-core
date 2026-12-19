# Build the merged tree in import order with J parallel jobs; restartable.
import os,re,sys,subprocess,time
src,out=sys.argv[1],sys.argv[2]; J=int(sys.argv[3])
LEAN='/home/user/lean/lean-4.33.1-linux/bin/lean'; pk='/home/user/lean/fc/.lake/packages'
LP=':'.join(f'{pk}/{p}/.lake/build/lib/lean' for p in ['Cli','batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','mathlib'])+':'+out
env=dict(os.environ,LEAN_PATH=LP)
mods={}
for dp,_,fs in os.walk(src):
    for f in fs:
        if f.endswith('.lean'):
            p=os.path.join(dp,f); mods[os.path.relpath(p,src)[:-5].replace('/','.')]=p
deps={m:sorted(set(x for x in re.findall(r'^import\s+([\w.]+)',open(p).read(),re.M) if x in mods)) for m,p in mods.items()}
rd={m:[] for m in mods}
for m,ds in deps.items():
    for d in ds: rd[d].append(m)
os.makedirs(out,exist_ok=True)
def done(m):
    o=os.path.join(out,*m.split('.'))+'.olean'
    return os.path.exists(o) and os.path.getmtime(o)>=os.path.getmtime(mods[m])
need={m:sum(1 for d in deps[m] if not done(d)) for m in mods}
ready=[m for m in mods if need[m]==0 and not done(m)]
skipped=[m for m in mods if done(m)]
for m in skipped: need[m]=-1
running={}; log=open(os.path.join(out,'_times.tsv'),'a'); fails=[]; tries={}
def fixfile(m):
    o=os.path.join(out,*m.split('.'))+'.err'; err=open(o).read(); p=mods[m]
    L=open(p,encoding='utf8').read().split('\n'); changed=False
    for li,co,ns in re.findall(r':(\d+):(\d+): error(?:\([^)]*\))?: [Uu]nknown namespace `([^`]+)`',err):
        li=int(li)-1; co=int(co); ln=L[li]
        mm=re.match(r'[\w.«»\']+',ln[co:])
        if mm: L[li]=ln[:co]+ln[co+mm.end():]; changed=True
    if changed:
        for i,ln in enumerate(L):
            if re.fullmatch(r'\s*open(\s+scoped)?\s*',ln): L[i]=''
            elif re.fullmatch(r'\s*open(\s+scoped)?\s+in\s*',ln): L[i]=''
        open(p,'w',encoding='utf8').write('\n'.join(L))
    return changed
while ready or running:
    while ready and len(running)<J:
        ready.sort(key=lambda m:len(rd[m])); m=ready.pop(); o=os.path.join(out,*m.split('.')); os.makedirs(os.path.dirname(o),exist_ok=True)
        ef=open(o+'.err','w')
        p=subprocess.Popen([LEAN,mods[m],'-R',src,'-o',o+'.olean','-i',o+'.ilean'],env=env,stdout=ef,stderr=subprocess.STDOUT); running[p.pid]=(m,time.time(),ef,p)
    pid,st,ru=os.wait4(-1,0); m,t0,ef,_p=running.pop(pid); ef.close(); _p.returncode=0; rc=os.waitstatus_to_exitcode(st)
    log.write(f'{m}\t{rc}\t{time.time()-t0:.1f}\t{ru.ru_utime+ru.ru_stime:.1f}\t{ru.ru_maxrss//1024}\n'); log.flush()
    if rc:
        o=os.path.join(out,*m.split('.'))
        for ext in ('.olean','.ilean'):
            if os.path.exists(o+ext): os.remove(o+ext)
    if rc and tries.get(m,0)<3 and fixfile(m):
        tries[m]=tries.get(m,0)+1; ready.append(m); continue
    if rc: fails.append(m); print('FAIL',m,flush=True); continue
    for r in rd[m]:
        need[r]-=1
        if need[r]==0: ready.append(r)
print('done; failed',fails,flush=True)
