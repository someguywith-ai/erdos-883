#!/usr/bin/env python3
"""S2 item 1: for every box's best explicit option (from a float screen JSON) rebuild the Hall list with class tags and
compute RUNS(v) = sum over the 4 interleave chains (bridge-A, bridge-B, T-A, T-B) of the number of maximal runs of
{class c : LB_c <= v}, maximised over thresholds v.  Rigorous cell bound: #real{LB<=v} <= q*Mass(v) + sum_f N_f/M + RUNS(v) + c0.
usage: runs.py n screen.json"""
import sys, json
n=int(sys.argv[1]); scr=sys.argv[2]
import os
sys.argv=['x','float',str(n),'533','799','6.1e-6',os.environ.get('MC','200')]
import cert_atoms_base as B
import numpy as np
from fractions import Fraction as Fr
M=B.M
def chain_runs(LBs, tags):
    pass
def build_tags(kind,kl,rh,dE,dS,muh,j,rs,x,y,orient):
    # copy of B.build (float) but returns (LB,W,tag) with tag=(fam,chain,c) for interior interleave pairs else None
    cv=B.cv; W1=B.W1; SH=B.SH
    t=muh-j
    if t>1-rh+1e-12 or t<-1e-12: return None
    if t<0: t=0.0
    nb=j
    if kind=='TU' and j<W1: return None
    if nb<3*W1: nb=0.0
    if nb>1e-9: bx,bw=B.cells(B.UV,B.UC,kl-SH-nb,kl-SH)
    else: bx,bw=[],0.0
    bx=list(bx)
    if len(bx)>=2:
        o1=bx[-1]; inter=B.iseq(bx[:-1]); bpath=[rs]+inter+[o1]; bend=o1; ni=len(inter)
    elif len(bx)==1: bpath=[rs,bx[0]]; bend=bx[0]; ni=0
    else: bpath=[rs]; bend=rs; ni=0
    off=1
    if kind=='UU' and t<=1e-12:
        inter=B.iseq(bx); bpath=[y]+inter+[rs]; bend=None; ni=len(inter)
    LB=[];W=[];T=[]
    if len(bpath)>1:
        pp=B.pairs(bpath); w=[bw if bw>0 else W1]*len(pp); w[0]=W1
        if len(pp)>1: w[-1]=W1
        lb=B.Llb(pp,dE,dS,rh,t)
        LB+=lb; W+=w
        for i in range(len(pp)):
            # interior pairs are pp[1:-1]; pair index i-1 within interleave of 'inter': A at even, B at odd
            if 1<=i<=len(pp)-2: T.append((0,(i-1)%2,(i-1)//2))
            else: T.append(None)
    if t>1e-12:
        tx,tw=B.cells(B.TV,B.TC,1-rh-t-SH,1-rh-SH)
        s=B.iseq(list(tx))
        sr=s[::-1] if orient else s
        seq=[x if kind=='TU' else y]+sr+[bend]
        pe=B.pairs(seq); w=[tw]*len(pe); w[0]=W1; w[-1]=W1
        LB+=B.Elb(pe,dE); W+=w
        L=len(s)
        for i in range(len(pe)):
            if 1<=i<=len(pe)-2:
                ii=i-1
                if orient: ii=(L-2)-ii   # pair index within original s order
                T.append((1,ii%2,ii//2))
            else: T.append(None)
    elif kind=='TU': return None
    return LB,W,T
def runs_max(LB,W,T):
    # chains: key (fam,chain) -> list of (c, LB)
    ch={}
    for lb,tg in zip(LB,T):
        if tg is None: continue
        ch.setdefault((tg[0],tg[1]),{})[tg[2]]=lb
    vs=sorted(set(float(v) for v in LB))
    best=0;bv=None
    for v in vs:
        tot=0
        for k,d in ch.items():
            cs=sorted(d); prev=None; r=0
            for c in cs:
                inn=d[c]<=v
                if inn and (prev is None or not prev): r+=1
                prev=inn
            tot+=r
        if tot>best: best=tot;bv=v
    return best,bv
if __name__=='__main__':
    d=json.load(open(scr)); res=[]
    for b,r in d['explicit']:
        if r[0]!='ok' or not r[1]: continue
        box=tuple(Fr(z) for z in b)
        par,_=B.explicit_candidates(box)
        kl,rh,dE,dS,muh,jlo,jhi,rs,x,y=par
        js=B.linspace(jlo,jhi,13)
        m0,kind,jj,orient=r[1][0]
        j=js[jj]
        out=build_tags(kind,float(kl),float(rh),float(dE),float(dS),float(muh),float(j),rs,x if kind=='TU' else None,y if kind=='UU' else None,orient)
        if out is None: continue
        LB,W,T=out
        rm,bv=runs_max(LB,W,T)
        res.append((rm,m0,[str(z) for z in b],kind,jj,orient,float(sum(1 for t in T if t))))
    res.sort(reverse=True)
    print('n',n,'q',n/6,'boxes',len(res),'max runs',res[0][:6],'; 0.005q=',0.005*n/6)
    import collections
    print('runs histogram top:',sorted(collections.Counter(r[0] for r in res).items())[-10:])
    print('runs among boxes with margin<0.08:',max([r[0] for r in res if r[1]<0.08],default=None))
