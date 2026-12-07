#!/usr/bin/env python3
"""EXACT adaptive-grid certification at a single n:  all boxes must satisfy  min(explicit,bulk) >= need  (exact Fractions),
failing boxes are replaced by their 8 children at step H/2 (valid cover).  usage: refine_exact.py n E RES [depth] [cT] [cU]
needs the level-0 float screen JSON screen_<n>.json already produced by `cert_atoms.py float n ...` (full box set)."""
import subprocess,sys,json,os
from fractions import Fraction as Fr
S='/tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad'
n=int(sys.argv[1]); E=int(sys.argv[2]); RES=int(sys.argv[3]); depth=int(sys.argv[4]) if len(sys.argv)>4 else 3
cT=sys.argv[5] if len(sys.argv)>5 else '799'; cU=sys.argv[6] if len(sys.argv)>6 else '533'
TAIL=Fr(35,10**6); need=Fr(E+RES)*6/n+TAIL
print('n',n,'need',float(need),'=',need)
def sh(mode,out,H,lim=None):
    env=dict(os.environ,OUT=out,NP='3'); 
    if lim: env['LIMIT']=lim
    return subprocess.run(['python3','cert_atoms.py',mode,str(n),cU,cT,'6.1e-6','200',str(H)],capture_output=True,text=True,env=env).stdout
H=Fr(1,20); out0=f'{S}/screen_{n}.json'
print(sh('exact',out0,H).strip())
d=json.load(open(out0.replace('screen','exact')))
def perbox(d):
    r={}
    for k,v in d['perbox'].items():
        if v[0] is not None: r[k]=Fr(v[0])
    for k,v in d['perbox_bulk'].items(): r[k]=min(r.get(k,Fr(9)),Fr(v))
    return r
res=perbox(d); worst_ok=min(m for m in res.values() if m>=need); bad=[k for k,m in res.items() if m<need]
print('level0 (H=1/20): boxes',len(res),'failing',len(bad),'worst passing',float(worst_ok))
nleaves=len(res)-len(bad); worst=worst_ok
for lev in range(1,depth+1):
    if not bad: break
    H2=H/2; kids=[]
    for k in bad:
        a,b,c=[Fr(z) for z in k.split(',')]
        for da in (0,1):
            for db in (0,1):
                for dc in (0,1):
                    a2=a+da*H2; b2=b+db*H2; c2=c+dc*H2
                    if b2<min(a2+H2,1): kids.append((a2,b2,c2))
    H=H2
    lim=f'{S}/rf_lim_{n}_{lev}.json'; out=f'{S}/screen_rf{n}_{lev}.json'
    json.dump([[str(z) for z in b] for b in kids],open(lim,'w'))
    sh('float',out,H,lim); print(sh('exact',out,H,lim).strip()[:200])
    d=json.load(open(out.replace('screen','exact'))); res=perbox(d)
    bad=[k for k,m in res.items() if m<need]; ok=[m for m in res.values() if m>=need]
    nleaves+=len(ok); 
    if ok: worst=min(worst,min(ok))
    print(f'level {lev} (H={H}): boxes {len(res)} failing {len(bad)} worst passing {float(min(ok)) if ok else None}',flush=True)
print('RESULT n=%d: unresolved boxes %d, leaves %d, worst leaf margin %s = %.8f, need %.8f ->'%(n,len(bad),nleaves,worst,float(worst),float(need)),'ALL EXACT OK' if not bad else 'FAIL')
