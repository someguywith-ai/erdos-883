#!/usr/bin/env python3
"""
Erdős #883 — n-independent certification of the BULK Lemma-G inequality (Step 4 of Lemma M), plus Task A.

Model (all masses in units of q = n/6):  units 2, T 1, E-pool 2, evens-pool (E u S) 3, S 1.
Per vertex certified value  rho_cert = max(1/2, (1-eta) * rho_{P0}(S(x)));  large-prime tail (Rankin bound eps_tail)
is added as extra mass at rho = 1/2 (valid without discarding anything, so it also works when D = 0).
Adversary (pointwise worst for the strategy): U = k lowest-rho units; deletes the r LIGHTEST T; D = k-1-r deletions,
split worst-case (D_E = min(D,2), rest in S) and subtracted from every candidate count.
Strategy: j bridges = lightest j of U, T-block = lightest t = m+1-j of T_A, heavy/light interleaving.
  T-block demands (pad + connectors) draw from E:           LB >= 2*rho(a)rho(b) - D_E
  bridge links draw from evens OR surviving unused T:       LB >= (3 rho rho' - D_E - D_S)^+ + (rho rho' - r - t)^+
Lemma G (sorted-degree Hall): certify  LB_(s) - s >= margin > 0  for all demand positions s <= mu.
Boxes in (kappa, rho_T, mu) use pessimistic parameters (kappa_lo, rho_T_hi, delta_hi, mu_hi, j <= min(kappa_lo, mu_hi)).
Usage:  python3 certify_883_bulk.py P0 eta eps_tail cells h
        e.g. python3 certify_883_bulk.py 43 0.08 1.5e-6 200 0.05
"""
import numpy as np, itertools, sys
from sympy import primerange
P0=int(sys.argv[1]); eta=float(sys.argv[2]); eps=float(sys.argv[3]); M=int(sys.argv[4]); h=float(sys.argv[5]); qq=float(sys.argv[6]); CC=799.0; aU=6*eps+(2/3)*CC/qq; aT=6*eps+CC/qq
PR=list(primerange(5,P0+1)); vals=[];mass=[]
for bits in itertools.product((0,1),repeat=len(PR)):
    d=1.0; r=1.0
    for p,b in zip(PR,bits):
        d*=(1/p if b else 1-1/p)
        if b: r*=1-1/p
    vals.append(max(0.5,(1-eta)*r)); mass.append(d)
vals=np.array(vals); mass=np.array(mass); o=np.argsort(vals); vals=vals[o]; mass=mass[o]
def pop(total,a):
    v=np.concatenate([[0.5],vals]); w=np.concatenate([[a],total*mass]); return v,np.cumsum(w)
UV,UC=pop(2.0,aU); TV,TC=pop(1.0,aT)
def Q(V,C,s): return V[np.minimum(np.searchsorted(C,s,side='right'),len(V)-1)]
def cells(V,C,a,b):
    if b-a<=1e-12: return np.zeros(0),0.0
    return Q(V,C,a+(b-a)*np.arange(M)/M),(b-a)/M
def interleave_prod(x):
    n=len(x); seq=np.empty(n); seq[0::2]=x[::-1][:(n+1)//2]; seq[1::2]=x[:n//2]; return seq[:-1]*seq[1:]
def marg(kl,rh,dE,dS,muh,j):
    t=muh-j
    if t>1-rh+1e-12: return None
    bx,bw=cells(UV,UC,kl-j,kl); tx,tw=cells(TV,TC,1-rh-t,1-rh); LB=[];W=[]
    if len(bx)>1:
        p=interleave_prod(bx); LB.append(np.maximum(0,3*p-dE-dS)+np.maximum(0,p-rh-t)); W.append(np.full(len(p),bw))
    if len(tx)>1:
        p=interleave_prod(tx); LB.append(np.maximum(0,2*p-dE)); W.append(np.full(len(p),tw))
    if not LB: return 9.9
    LB=np.concatenate(LB); W=np.concatenate(W); o=np.argsort(LB); LB=LB[o]; S=np.cumsum(W[o])
    return float(np.min(LB-S))-2/M
worst=(9,None); bad=[]; strip=[]; nb=0
for a in np.arange(0,2-1e-9,h):
    for b in np.arange(0,min(a+h,1)-1e-9,h):
        for c in np.arange(0,1-1e-9,h):
            kl,kh=a,a+h; rl,rh=b,min(b+h,kh,1.0); muh=c+h
            d=kh-rl; dE=min(d,2.0); dS=min(d-dE,1.0)
            jlo=max(0,muh-(1-rh)); jhi=min(kl,muh); nb+=1
            if jhi<jlo-1e-12: strip.append((round(a,3),round(b,3),round(c,3))); continue
            m=max((x for x in (marg(kl,rh,dE,dS,muh,j) for j in np.linspace(jlo,jhi,13)) if x is not None),default=-9)
            if m<worst[0]: worst=(m,(round(a,3),round(b,3),round(c,3)))
            if m<0: bad.append((round(a,3),round(b,3),round(c,3)))
print(f"P0={P0} eta={eta} eps_tail={eps} cells={M} h={h}: {nb} boxes")
print(f"  feasible boxes: worst certified margin {worst[0]:.8f} (box corner kappa,rho_T,mu = {worst[1]}); failing: {len(bad)}")
print(f"  diagonal strip boxes (r = k-1, m ~ q: all of U forced) needing the separate pointwise check: {len(strip)}")
sm=min((marg(k,k,0,0,1.0,k),k) for k in np.arange(h/10,1+1e-9,h/10))
print(f"  strip pointwise check (rho_T=kappa, mu=1, D=0, j=k): worst margin {sm[0]:.8f} at kappa={sm[1]:.3f}")
