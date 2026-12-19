"""Last step, run after merge.py and the g497 append (scripts/data/g497-append.lean).
Renames merged modules Z.gN to PoincareCore.Part(N+1), drops import lines already implied by
other imports, and adds a header with the upstream copyright lines (scripts/data/notices.json,
collected from the first comment block of each upstream member file listed in
scripts/data/groups.frozen.json). Usage: python3 rename_and_notices.py MERGED_DIR OUT_DIR"""
import re, sys, os, json
src_dir, out = sys.argv[1], sys.argv[2]
here = os.path.dirname(os.path.abspath(__file__))
N = json.load(open(os.path.join(here, 'data', 'notices.json')))
src = {}
for f in os.listdir(os.path.join(src_dir, 'Z')):
    g = int(re.search(r'g(\d+)\.lean', f).group(1))
    src[g] = open(os.path.join(src_dir, 'Z', f), encoding='utf-8').read()
imp = {g: [int(x) for x in re.findall(r'^import Z\.g(\d+)\s*$', t, re.M)] for g, t in src.items()}
clo = {}
def C(g):
    if g not in clo:
        s = set()
        for d in imp[g]: s |= {d} | C(d)
        clo[g] = s
    return clo[g]
for g in sorted(imp): C(g)
os.makedirs(os.path.join(out, 'PoincareCore'), exist_ok=True)
for g, t in src.items():
    keep = {d for d in imp[g] if not any(d in clo[e] for e in imp[g] if e != d)}
    t = re.sub(r'^import Z\.g(\d+)[ \t]*\n',
               lambda m: f'import PoincareCore.Part{int(m.group(1))+1:03d}\n' if int(m.group(1)) in keep else '',
               t, flags=re.M)
    h = ('/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).\n'
         'Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.')
    if N[f'Z.g{g}']: h += '\n' + '\n'.join(N[f'Z.g{g}'])
    open(os.path.join(out, 'PoincareCore', f'Part{g+1:03d}.lean'), 'w', encoding='utf-8').write(h + ' -/\n' + t)
open(os.path.join(out, 'PoincareCore.lean'), 'w').write('/- PoincareCore: root module. See README.md. -/\nimport PoincareCore.Part498\n')
