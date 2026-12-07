#!/usr/bin/env python3
"""R6: bulk + explicit-defect + strip certification with CRT atoms eps_n, dtype-generic (float screen / exact Fractions).
 usage: cert_atoms.py MODE n [cU cT eps cells h Wexp top]       MODE in {float, exact, screen}
   float : numpy float screen of all boxes; writes best options to JSON (arg env OUT)
   exact : reads JSON of candidate options and re-evaluates them in exact Fraction arithmetic (rigorous lower bound
           on the per-box margin: any option realises a strategy, so max over options >= value of the chosen one).
 Model = agents/r2/cert_explicit.py (explicit defect edge, forced vertices, T-links) + agents/r5/bulk_atom.py (CRT atoms),
 with: P0=31, eta=1/10, atoms a_U=6eps+cU/q, a_T=6eps+cT/q at value 1/2 (R1 Lemma C), q=n/6, forced-item weight 1/q and
 rank shift SH=4/q (R2 Lemma X) with the REAL q (cert_explicit hard-coded q0=355617/6), defect existence thresholds
 (2^W+2)/q (inclusion-exclusion error of the existence counts B2), quantile = LEFT inverse (pessimistic ties, rigorous),
 -2/M cell allowance as in the baseline."""
import sys, os, json, itertools
import numpy as np
from fractions import Fraction as Fr
from bisect import bisect_left
MODE=sys.argv[1]; NN=int(sys.argv[2])
cU=int(sys.argv[3]) if len(sys.argv)>3 else 533
cT=int(sys.argv[4]) if len(sys.argv)>4 else 799
EPS=Fr(sys.argv[5]) if len(sys.argv)>5 else Fr(61,10**7)
M=int(sys.argv[6]) if len(sys.argv)>6 else 200
H=Fr(sys.argv[7]) if len(sys.argv)>7 else Fr(1,20)
Wexp=int(sys.argv[8]) if len(sys.argv)>8 else 5
BOUND_RULE=int(os.environ.get('BR','1'))
TS=int(os.environ.get('TS','0'))   # S2: keep j in [muh-(1-rh)+TS/q, min(kl,muh)-TS/q]
FL = (MODE!='exact')
QQ=Fr(NN,6)
PR=[5,7,11,13,17,19,23,29,31]; Mp=1
for p in PR: Mp*=p
ETA=Fr(1,10)
sig=[]
for bits in itertools.product((0,1),repeat=len(PR)):
    dn=1; rn=1
    for p,b in zip(PR,bits):
        dn*= 1 if b else p-1; rn*= (p-1) if b else p
    sig.append((max(Fr(1,2),(1-ETA)*Fr(rn,Mp)),Fr(dn,Mp)))
assert sum(m for _,m in sig)==1
sig.sort(key=lambda t:t[0])
cv=(lambda x: float(x)) if FL else (lambda x: x)
aU=6*EPS+Fr(cU)/QQ; aT=6*EPS+Fr(cT)/QQ
def pop(total,a):
    V=[Fr(1,2)]+[v for v,_ in sig]; acc=a; C=[acc]
    for _,m in sig:
        acc+=total*m; C.append(acc)
    return [cv(x) for x in V],[cv(x) for x in C]
UV,UC=pop(2,aU); TV,TC=pop(1,aT)
if FL: UVa,UCa,TVa,TCa=map(np.array,(UV,UC,TV,TC))
def Q(V,C,s):                       # LEFT inverse: min{V: C>=s}
    if FL:
        Va,Ca=(UVa,UCa) if V is UV else (TVa,TCa)
        return Va[np.minimum(np.searchsorted(Ca,s,side='left'),len(V)-1)]
    return V[min(bisect_left(C,s),len(V)-1)]
def Fm(V,C,y):                      # mass of values < y
    i=bisect_left(V,y); return cv(0) if i==0 else C[i-1]
def cells(V,C,a,b):
    if b-a<=(cv(Fr(1,10**9)) if FL else 0): return [],cv(0)
    w=(b-a)/M
    pos=[a+w*i for i in range(M)]
    if FL:
        Va,Ca=(UVa,UCa) if V is UV else (TVa,TCa)
        return Va[np.minimum(np.searchsorted(Ca,np.array(pos),side='left'),len(V)-1)].tolist(),w
    return [Q(V,C,p) for p in pos],w
def iseq(x):
    n=len(x)
    if n==0: return []
    seq=[None]*n; seq[0::2]=x[::-1][:(n+1)//2]; seq[1::2]=x[:n//2]; return seq
def pairs(s): return [s[i]*s[i+1] for i in range(len(s)-1)]
def pos0(x): return x if x>0 else x*0
ZERO=cv(0)
def hall(LB,W):
    o=sorted(range(len(LB)),key=LB.__getitem__)
    s=ZERO; best=None
    for i in o:
        s+=W[i]; d=LB[i]-s
        if best is None or d<best: best=d
    return best-cv(Fr(2,M))
def Elb(p,dE): return [2*x-dE for x in p]
def Llb(p,dE,dS,rh,t): return [pos0(3*x-dE-dS)+pos0(x-rh-t) for x in p]
W1=cv(1/QQ); SH=cv(4/QQ); THR=cv((Fr(2**Wexp+2))/QQ)
def build(kind,kl,rh,dE,dS,muh,j,rs,x,y,orient):
    t=muh-j
    if t>1-rh+cv(Fr(1,10**12)) or t<-cv(Fr(1,10**12)): return None
    if t<0: t=ZERO
    # frozen-model convention (pessimistic for all q>=q0): free window length = j (forced items are EXTRA, weight W1 each)
    nb=j
    if kind=='TU' and j<W1: return None
    if nb<3*W1: nb=ZERO
    if nb>cv(Fr(1,10**9)): bx,bw=cells(UV,UC,kl-SH-nb,kl-SH)
    else: bx,bw=[],ZERO
    if len(bx)>=2:
        o1=bx[-1]; bpath=[rs]+iseq(bx[:-1])+[o1]; bend=o1
    elif len(bx)==1: bpath=[rs,bx[0]]; bend=bx[0]
    else: bpath=[rs]; bend=rs
    if kind=='UU' and t<=cv(Fr(1,10**12)):
        bpath=[y]+iseq(bx)+[rs]; bend=None
    LB=[];W=[]
    if len(bpath)>1:
        pp=pairs(bpath); w=[bw if bw>0 else W1]*len(pp); w[0]=W1
        if len(pp)>1: w[-1]=W1
        LB+=Llb(pp,dE,dS,rh,t); W+=w
    if t>cv(Fr(1,10**12)):
        tx,tw=cells(TV,TC,1-rh-t-SH,1-rh-SH)
        s=iseq(tx)
        if orient: s=s[::-1]
        seq=[x if kind=='TU' else y]+s+[bend]
        pe=pairs(seq); w=[tw]*len(pe); w[0]=W1; w[-1]=W1
        LB+=Elb(pe,dE); W+=w
    elif kind=='TU': return None
    return LB,W
X=[Fr(1,2)+Fr(i,100) for i in range(51)]
def best_x(rs,rh):
    ok=[x for x in X if (rs-Fm(TV,TC,cv(x)))-rh>THR]; return cv(max(ok)) if ok else None
def best_y(kl,rs):
    ok=[y for y in X if kl-Fm(UV,UC,cv(y))-2*(1-rs)>THR]; return cv(max(ok)) if ok else None
def linspace(a,b,n): return [a+(b-a)*Fr(i,n-1) for i in range(n)]
def explicit_candidates(box):
    a,b,c=box; kl=a; kh=a+H; rl=b; rh=min(b+H,kh,Fr(1)); muh=c+H; d=kh-rl; dE=min(d,Fr(2)); dS=min(d-dE,Fr(1))
    jlo0=max(Fr(0),muh-(1-rh)); jhi0=min(kl,muh); jlo=jlo0+Fr(TS)/QQ if TS else jlo0; jhi=min(kl-Fr(TS)/QQ,muh) if TS else jhi0
    if jhi0<jlo0: return 'strip',None
    if jhi<jlo: return 'deg',None
    rs=Q(UV,UC,cv(kl))
    x=best_x(rs,cv(rh)); y=best_y(cv(kl),rs)
    return (kl,rh,dE,dS,muh,jlo,jhi,rs,x,y),None
def eval_option(par,kind,j,orient):
    kl,rh,dE,dS,muh,jlo,jhi,rs,x,y=par
    p=x if kind=='TU' else y
    if p is None: return None
    # S2 (RES derivation): at a TIGHT option (T nearly exhausted or all kl*q units used) integer rounding may force up to
    # one extra bridge (T-tight) / one extra T vertex (U-tight) beyond the model; Shift Lemma needs their LB >= s+c, guaranteed
    # (s+c<=0.2q for q>=14k) only if the floor LB of the extra pair is >= 0.2: bridges (3/4-dE-dS), T-vertex (1/2-dE).
    if BOUND_RULE:
        t_=muh-j
        if t_>=Fr(2)/QQ and t_>=1-rh-Fr(2)/QQ and (Fr(3,4)-dE-dS)<Fr(1,5): return None
        if j>=kl-Fr(2)/QQ and (Fr(1,2)-dE)<Fr(1,5): return None
    if kind=='UU' and j<2/QQ: return None
    r=build(kind,cv(kl),cv(rh),cv(dE),cv(dS),cv(muh),cv(j),rs,x if kind=='TU' else None,y if kind=='UU' else None,orient)
    if r is None: return None
    return hall(*r)
def boxes():
    out=[]
    a=Fr(0)
    while a<2:
        if a>0:
            b=Fr(0)
            while b<min(a+H,1):
                c=Fr(0)
                while c<1:
                    out.append((a,b,c)); c+=H
                b+=H
        a+=H
    return out
def box_screen(box,top=3):
    par,_=explicit_candidates(box)
    if par=='strip': return ('strip',[])
    if par=='deg': return ('deg',[])
    kl,rh,dE,dS,muh,jlo,jhi,rs,x,y=par
    res=[]
    for jj,j in enumerate(linspace(jlo,jhi,13)):
        for kind in ('TU','UU'):
            for orient in (0,1):
                m=eval_option(par,kind,j,orient)
                if m is not None: res.append((float(m),kind,jj,orient))
    res.sort(reverse=True)
    return ('ok',res[:top])
def bulk_marg(box):
    a,b,c=box; kl=a; kh=a+H; rl=b; rh=min(b+H,kh,Fr(1)); muh=c+H; d=kh-rl; dE=min(d,Fr(2)); dS=min(d-dE,Fr(1))
    jlo0=max(Fr(0),muh-(1-rh)); jhi0=min(kl,muh); jlo=jlo0+Fr(TS)/QQ if TS else jlo0; jhi=min(kl-Fr(TS)/QQ,muh) if TS else jhi0
    if jhi0<jlo0: return 'strip',None
    if jhi<jlo: return 'deg',None
    res=[]
    for jj,j in enumerate(linspace(jlo,jhi,13)):
        t=muh-j
        if t>1-rh: continue
        bx,bw=cells(UV,UC,cv(kl-j),cv(kl)); tx,tw=cells(TV,TC,cv(1-rh-t),cv(1-rh)); LB=[];W=[]
        if len(bx)>1:
            seq=iseq(bx); p=pairs(seq); LB+=Llb(p,cv(dE),cv(dS),cv(rh),cv(t)); W+=[bw]*len(p)
        if len(tx)>1:
            seq=iseq(tx); p=pairs(seq); LB+=Elb(p,cv(dE)); W+=[tw]*len(p)
        m=cv(Fr(99)) if not LB else hall(LB,W)
        res.append((float(m),jj))
    res.sort(reverse=True)
    return ('ok',res[:2])

def strip_points():
    return [Fr(i,200) for i in range(1,201)]
def strip_screen(k):
    rsk=Q(UV,UC,cv(k))
    par=(k,k,Fr(0),Fr(0),Fr(1),k,k,rsk,best_x(rsk,cv(k)),best_y(cv(k),rsk))
    res=[]
    for kind in ('TU','UU'):
        for orient in (0,1):
            m=eval_option(par,kind,k,orient)
            if m is not None: res.append((float(m),kind,0,orient))
    res.sort(reverse=True); return res[:3]
def exact_box(item):
    box,cands,kind_of=item
    if kind_of=='explicit':
        par,_=explicit_candidates(box); kl,rh,dE,dS,muh,jlo,jhi,rs,x,y=par
        js=linspace(jlo,jhi,13); best=None
        for (mf,kind,jj,orient) in cands:
            m=eval_option(par,kind,js[jj],orient)
            if m is not None and (best is None or m>best): best=m
        return box,best
    else:
        a,b,c=box; kl=a; kh=a+H; rl=b; rh=min(b+H,kh,Fr(1)); muh=c+H; d=kh-rl; dE=min(d,Fr(2)); dS=min(d-dE,Fr(1))
        jlo0=max(Fr(0),muh-(1-rh)); jhi0=min(kl,muh); jlo=jlo0+Fr(TS)/QQ if TS else jlo0; jhi=min(kl-Fr(TS)/QQ,muh) if TS else jhi0; js=linspace(jlo,jhi,13); best=None
        for (mf,jj) in cands:
            j=js[jj]; t=muh-j
            bx,bw=cells(UV,UC,kl-j,kl); tx,tw=cells(TV,TC,1-rh-t,1-rh); LB=[];W=[]
            if len(bx)>1:
                p=pairs(iseq(bx)); LB+=Llb(p,dE,dS,rh,t); W+=[bw]*len(p)
            if len(tx)>1:
                p=pairs(iseq(tx)); LB+=Elb(p,dE); W+=[tw]*len(p)
            m=Fr(99) if not LB else hall(LB,W)
            if best is None or m>best: best=m
        return box,best
def exact_strip(item):
    k,cands=item
    rsk=Q(UV,UC,k); par=(k,k,Fr(0),Fr(0),Fr(1),k,k,rsk,best_x(rsk,k),best_y(k,rsk)); best=None
    for (mf,kind,jj,orient) in cands:
        m=eval_option(par,kind,k,orient)
        if m is not None and (best is None or m>best): best=m
    return k,best
if __name__=='__main__':
    from multiprocessing import Pool
    out=os.environ.get('OUT',f'/tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad/screen_{NN}.json')
    NP=int(os.environ.get('NP','3'))
    bx=boxes()
    if os.environ.get('LIMIT'):
        lim=set(tuple(b) for b in json.load(open(os.environ['LIMIT'])))
        bx=[b for b in bx if tuple(str(z) for z in b) in lim]
    if MODE=='float':
        with Pool(NP) as P:
            ex=P.map(box_screen,bx,chunksize=40); bu=P.map(bulk_marg,bx,chunksize=40)
        ss=[strip_screen(k) for k in strip_points()]
        json.dump({'n':NN,'explicit':[(list(map(str,b)),r) for b,r in zip(bx,ex)],'bulk':[(list(map(str,b)),r) for b,r in zip(bx,bu)],
                   'strip':[(str(k),r) for k,r in zip(strip_points(),ss)]},open(out,'w'))
        okE=[(r[1][0][0],b) for b,r in zip(bx,ex) if r[0]=='ok' and r[1]]
        okB=[(r[1][0][0],b) for b,r in zip(bx,bu) if r[0]=='ok' and r[1]]
        print(f"[float n={NN}] boxes {len(bx)}; explicit worst {min(okE)[0]:.9f} at {[float(z) for z in min(okE)[1]]}; bulk worst {min(okB)[0]:.9f} at {[float(z) for z in min(okB)[1]]}; strip worst {min(r[0][0] for r in ss if r):.4f}; nstripboxes {sum(1 for r in ex if r[0]=='strip')}; NDEG {sum(1 for r in ex if r[0]=='deg')} {[b for b,r in zip(bx,ex) if r[0]=='deg'][:6]}; noopt {sum(1 for r in ex if r[0]=='ok' and not r[1])}")
    else:
        d=json.load(open(out))
        items=[(tuple(Fr(z) for z in b),[tuple(c) for c in r[1]],'explicit') for b,r in d['explicit'] if r[0]=='ok']
        itemsB=[(tuple(Fr(z) for z in b),[tuple(c) for c in r[1]],'bulk') for b,r in d['bulk'] if r[0]=='ok']
        with Pool(NP) as P:
            rE=P.map(exact_box,items,chunksize=20); rB=P.map(exact_box,itemsB,chunksize=20)
            rS=P.map(exact_strip,[(Fr(k),[tuple(c) for c in r]) for k,r in d['strip']],chunksize=10)
        mE=min((m,b) for b,m in rE if m is not None); mB=min((m,b) for b,m in rB if m is not None)
        mS=min((m,k) for k,m in rS if m is not None)
        nE=sum(1 for b,m in rE if m is None); nB=sum(1 for b,m in rB if m is None)
        print(f"[EXACT n={NN} cU={cU} cT={cT} eps={EPS}] explicit worst margin {mE[0]} = {float(mE[0]):.8f} at {[str(z) for z in mE[1]]}; bulk worst {mB[0]} = {float(mB[0]):.8f} at {[str(z) for z in mB[1]]}; strip worst {float(mS[0]):.6f} at k={mS[1]}; boxes without option: explicit {nE} bulk {nB}")
        json.dump({'n':NN,'explicit':str(mE[0]),'bulk':str(mB[0]),'strip':str(mS[0]),
                   'perbox':{ ','.join(str(z) for z in b):[str(m) if m is not None else None, None] for b,m in rE},
                   'perbox_bulk':{ ','.join(str(z) for z in b):str(m) for b,m in rB if m is not None},
                   'strip_pts':{str(k):str(m) for k,m in rS if m is not None}},open(out.replace('screen','exact').replace('ad_out','ad_exact'),'w'))
