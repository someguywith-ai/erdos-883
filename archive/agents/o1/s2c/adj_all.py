#!/usr/bin/env python3
"""S2 item 1: replace the flat cell allowance 2/M (=0.01) by the EXACT rigorous allowance of the cell lemma, per (box, option):
   allow = deficit_b + deficit_T + (RUNS + C0)/q,     (q-units)
   explicit model: deficit_b = 2*nb/M (interior of M-1 cells; nb/M if UU t=0), deficit_T = t/M;   bulk model: (j+t)/M.
   RUNS = max_v sum over the 4 interleave chains of #maximal runs of {c : LB_c <= v}.   C0 = 6 (end pairs, class-boundary roundings).
 adjusted margin = (hall margin without allowance) - allow = (float margin + 2/M) - allow.
 usage: adj_margin.py n screen.json need"""
import sys, json
NARGS=sys.argv[:]
import runs as R            # parses argv[1],argv[2] itself
B=R.B
from fractions import Fraction as Fr
n=int(NARGS[1]); scr=NARGS[2]; need=float(NARGS[3]); import os; C0=int(os.environ.get('C0','6'))+int(os.environ.get('RUNSPLUS','0')); q=n/6; M=B.M
d=json.load(open(scr))
def rb_bulk(box,jj):
    a,b,c=box; kl=a; kh=a+B.H; rl=b; rh=min(b+B.H,kh,Fr(1)); muh=c+B.H; dd=kh-rl; dE=min(dd,Fr(2)); dS=min(dd-dE,Fr(1))
    jlo=max(Fr(0),muh-(1-rh)); jhi=min(kl,muh)
    j=B.linspace(jlo,jhi,13)[jj]; t=muh-j
    bx,bw=B.cells(B.UV,B.UC,B.cv(kl-j),B.cv(kl)); tx,tw=B.cells(B.TV,B.TC,B.cv(1-rh-t),B.cv(1-rh))
    LB=[];W=[];T=[]
    if len(bx)>1:
        p=B.pairs(B.iseq(list(bx))); l=B.Llb(p,float(dE),float(dS),float(rh),float(t)); LB+=l; W+=[bw]*len(p); T+=[(0,i%2,i//2) for i in range(len(p))]
    if len(tx)>1:
        p=B.pairs(B.iseq(list(tx))); l=B.Elb(p,float(dE)); LB+=l; W+=[tw]*len(p); T+=[(1,i%2,i//2) for i in range(len(p))]
    rm,_=R.runs_max(LB,W,T)
    return rm,(float(j)+float(t))/M
PER={}
worstE=(9,None); worstB=(9,None); failsE=[]; failsB=[]; maxrunsE=0; maxrunsB=0
for (bk,r) in d['explicit']:
    if r[0]!='ok' or not r[1]: continue
    box=tuple(Fr(z) for z in bk)
    par,_=B.explicit_candidates(box); kl,rh,dE,dS,muh,jlo,jhi,rs,x,y=par; js=B.linspace(jlo,jhi,13)
    best=None
    for (m0,kind,jj,orient) in r[1]:
        j=float(js[jj]); t=float(muh)-j
        out=R.build_tags(kind,float(kl),float(rh),float(dE),float(dS),float(muh),j,rs,x if kind=='TU' else None,y if kind=='UU' else None,orient)
        if out is None: continue
        LB,W,T=out; rm,_=R.runs_max(LB,W,T); maxrunsE=max(maxrunsE,rm)
        nb=j; normal=not(kind=='UU' and t<=1e-12)
        db=(2*nb/M if normal else nb/M); dT=max(t,0)/M
        allow=db+dT+(rm+C0)/q
        adj=m0+2/M-allow
        if best is None or adj>best: best=adj
    if best is None: continue
    PER['E:'+','.join(bk)]=best
    if best<worstE[0]: worstE=(best,bk)
    if best<need: failsE.append((bk,best))
for (bk,r) in d['bulk']:
    if r[0]!='ok' or not r[1]: continue
    box=tuple(Fr(z) for z in bk); best=None
    for (m0,jj) in r[1]:
        rm,dfc=rb_bulk(box,jj); maxrunsB=max(maxrunsB,rm)
        adj=m0+2/M-(dfc+(rm+C0)/q)
        if best is None or adj>best: best=adj
    if best is None: continue
    PER['B:'+','.join(bk)]=best
    if best<worstB[0]: worstB=(best,bk)
    if best<need: failsB.append((bk,best))
print(f'n={n} q={q:.1f} need={need:.6f}  (flat allowance 0.01 replaced by exact cell-lemma allowance)')
print(f' explicit: worst adjusted margin {worstE[0]:.6f} at {worstE[1]}; boxes below need {len(failsE)}; max RUNS {maxrunsE}')
print(f' bulk    : worst adjusted margin {worstB[0]:.6f} at {worstB[1]}; boxes below need {len(failsB)}; max RUNS {maxrunsB}')
print(' sample fails:',failsE[:5],failsB[:5])

if os.environ.get('PEROUT'): json.dump(PER,open(os.environ['PEROUT'],'w'))
