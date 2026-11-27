#!/usr/bin/env python3
"""adaptive box refinement (valid cover: children of a box at step H are boxes at step H/2) for a given n.
usage: adapt.py LIMIT n RES TAIL EMODE [depth]   -> prints worst leaf margin and whether all leaves >= need"""
import subprocess,sys,json,os
from fractions import Fraction as Fr
import w2 as W2mod
S='/tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad'
def Wf(n):
    pr=1;w=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43):
        if pr*p<=n: pr*=p;w+=1
        else: break
    return w
def run(boxes,n,H,cT='799',cU='533'):
    lim=f'{S}/ad_lim_{n}.json'; out=f'{S}/ad_out_{n}.json'
    json.dump([[str(z) for z in b] for b in boxes],open(lim,'w'))
    env=dict(os.environ,LIMIT=lim,OUT=out,NP='3')
    subprocess.run(['python3','cert_atoms.py','float',str(n),cU,cT,'6.1e-6','200',str(H)],capture_output=True,text=True,env=env)
    d=json.load(open(out)); res={}
    for key in ('explicit','bulk'):
        for b,r in d[key]:
            if r[0]=='ok' and r[1]:
                k=tuple(Fr(z) for z in b); res[k]=min(res.get(k,9),r[1][0][0])
    return res
def adapt(n,RES,TAIL,emode,limit,depth=3,cT='799'):
    E=4**Wf(n) if emode=='W' else 2**W2mod.W2(n)
    need=(E+RES)/(n/6)+TAIL
    boxes=[tuple(Fr(z) for z in b) for b in json.load(open(limit))]; H=Fr(1,20); worstleaf=9; nl=0
    for lev in range(depth+1):
        res=run(boxes,n,H,cT); bad=[b for b,m in res.items() if m<need]
        for b,m in res.items():
            if m>=need: worstleaf=min(worstleaf,m); nl+=1
        if lev==depth or not bad: 
            if bad: worstleaf=min(worstleaf,min(res[b] for b in bad))
            return need,worstleaf,len(bad),nl,H
        H2=H/2; boxes=[]
        for (a,b,c) in bad:
            for da in (0,1):
                for db in (0,1):
                    for dc in (0,1):
                        a2=a+da*H2; b2=b+db*H2; c2=c+dc*H2
                        if b2<min(a2+H2,1): boxes.append((a2,b2,c2))
        H=H2
if __name__=='__main__':
    lim,n,RES,TAIL,emode=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),sys.argv[5]
    depth=int(sys.argv[6]) if len(sys.argv)>6 else 3
    need,w,nb,nl,H=adapt(n,RES,TAIL,emode,lim,depth)
    print(n,'need',need,'worst leaf',w,'unresolved boxes',nb,'ok leaves',nl,'final H',H,'ALLOK' if nb==0 else 'FAIL',flush=True)
