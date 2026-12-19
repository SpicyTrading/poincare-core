# Keep application arguments to the right of a mid-line `by` block's column after names shrink.
import re
IDC=r"[A-Za-z_α-κμ-ωΑ-ΟΡ΢Τ-Ωϊ-ϻἀ-῾℀-⅏\U0001d49c-\U0001d59f][A-Za-z_0-9'!?α-κμ-ωΑ-ΟΡ΢Τ-Ωϊ-ϻἀ-῾℀-⅏\U0001d49c-\U0001d59f₀-₉ₐ-ₜᵢ-ᵪⱼ]*"
HEAD=re.compile(r"^(\s*[(@⟨]*)((?:"+IDC+r")(?:\.(?:"+IDC+r"))*)( +)(?=\S)")
OPEN=re.compile(r"(?:\busing|\bexact|\brefine|\bapply|:=|<\||=>|\$)\s*$")
BY=re.compile(r"(?<![\w.'])by +(?=\S)")
def fix(lines):
    out=[]; n=0
    for i,ln in enumerate(lines):
        m=HEAD.match(ln)
        if m and ln[:1]==' ':
            c=len(ln)-len(ln.lstrip(' ')); arg=m.end(); T=-1
            pl=out[-1] if out else ''
            if OPEN.search(pl):
                for b in BY.finditer(pl):
                    if b.end()>c: T=max(T,b.end())
            if T>=0 and arg<=T:
                ln=ln[:m.end(2)]+' '*(T+1-m.end(2))+ln[m.end(2)+len(m.group(3)):]; n+=1
        out.append(ln)
    return out,n
KW=re.compile(r"^(rw|rwa|simp|simpa|simp_all|exact|exacts|have|show|refine|refine'|apply|intro|intros|obtain|rcases|linarith|nlinarith|norm_num|positivity|field_simp|ring|ring_nf|constructor|use|calc|unfold|dsimp|split_ifs|by_cases|cases|induction|filter_upwards|gcongr|congr|ext|funext|specialize|set|let|change|convert|omega|aesop|tauto|trivial|rfl|subst|push_neg|contrapose|exfalso|left|right|nth_rw|conv|suffices|replace|clear|haveI|letI|infer_instance|continuity|fun_prop|measurability|bound|decide|·)\b")
def _bal(s):
    d=0
    for ch in s:
        if ch in '([{⟨': d+=1
        elif ch in ')]}⟩': d-=1
    return d
_fix1=fix
def fix(lines):
    # a tactic block that starts mid-line after `by`, with later tactics aligned under the first:
    # when names before `by` shrink, move the later tactics left to the first tactic's new column
    lines,n=_fix1(lines); out=list(lines); i=1
    while i<len(out):
        p=out[i-1]; ln=out[i]
        ms=list(BY.finditer(p))
        if ln.strip() and ms and p[:ms[-1].start()].strip() and _bal(p[ms[-1].end():])==0 and KW.match(ln.lstrip()):
            T=ms[-1].end(); c=len(ln)-len(ln.lstrip(' '))
            if c>T:
                d=c-T; j=i
                while j<len(out) and (not out[j].strip() or len(out[j])-len(out[j].lstrip(' '))>=c):
                    if out[j].strip(): out[j]=out[j][d:]
                    j+=1
                n+=1; i=j; continue
        i+=1
    return out,n

FIRSTBAR=re.compile(r'\bfirst\s+\|')
SEPBAR=re.compile(r'(?<=\s)\|(?=\s|$)')
_fix2=fix
def fix(lines):
    # `first | a | b |` continued on later lines: Lean wants every later `|` at or right of
    # the first `|`; shorter names can pull a later `|` left of it, so indent those lines.
    lines,n=_fix2(lines); out=list(lines)
    for i,ln in enumerate(out):
        m=FIRSTBAR.search(ln)
        if not m: continue
        B=m.end()-1; ind=len(ln)-len(ln.lstrip(' ')); j=i+1
        while j<len(out) and out[j].strip() and len(out[j])-len(out[j].lstrip(' '))>ind and out[j-1].rstrip().endswith('|') and not FIRSTBAR.search(out[j]):
            bars=[b.start() for b in SEPBAR.finditer(out[j])]
            if bars and min(bars)<B:
                out[j]=' '*(B-min(bars))+out[j]; n+=1
            j+=1
    return out,n
