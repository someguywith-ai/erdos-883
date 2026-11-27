#!/usr/bin/env python3
"""S2 item 3 ('m below j'): for every box, with the box's chosen grid value j*, certify the PURE-BRIDGE shape (UU, t=0, j'=j*) that is used
when the actual m satisfies m+1 <= j* q + O(1) (then j'=m+1 <= j* q, t'=0; the list of j'<=j* bridges is an injection-dominated sub-list by L4(b)).
Margin of that shape must be >= need.  usage: t0check.py n screen.json need"""
import sys, json
n=int(sys.argv[1]); scr=sys.argv[2]; need=float(sys.argv[3])
sys.argv=['x','float',str(n),'533','799','6.1e-6']
import cert_s2 as B
from fractions import Fraction as Fr
d=json.load(open(scr)); worst=(9,None); fails=[]; nb=0
for b,r in d['explicit']:
    if r[0]!='ok' or not r[1]: continue
    box=tuple(Fr(z) for z in b)
    par,_=B.explicit_candidates(box)
    kl,rh,dE,dS,muh,jlo,jhi,rs,x,y=par
    js=B.linspace(jlo,jhi,13)
    # all grid values that appear in the top options of the box
    for jj in set(c[2] for c in r[1]):
        j=js[jj]
        p2=(kl,rh,dE,dS,j,jlo,jhi,rs,x,y)      # muh := j  => t=0
        best=None
        for o in (0,1):
            v=B.eval_option(p2,'UU',j,o)
            if v is not None and (best is None or v>best): best=v
        nb+=1
        if best is None: fails.append((b,float(j),'none')); continue
        if float(best)<worst[0]: worst=(float(best),(b,float(j)))
        if float(best)<need: fails.append((b,float(j),float(best)))
print(f'n={n} need={need:.6f}: checked {nb} (box,j*) pairs; worst t=0 UU margin {worst[0]:.6f} at {worst[1]}; below need: {len(fails)}')
print(fails[:10])
