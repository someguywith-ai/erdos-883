#!/usr/bin/env python3
"""Empirical check of (H-CRT)+Lemma C on the real integers: for every y, #{x<=n unit: cert(x)<=y} <= q F_U(y) (with atoms),
same for T, and rank domination x_(i) >= Q_left(i/q).  cert(x)=1/2 if prod_{p|x,p>31}(1-1/p)<0.9 else max(1/2,0.9*rho_31(x))."""
import sys, numpy as np, itertools
from fractions import Fraction as Fr
n=int(sys.argv[1]); q=n/6.0; eps=6.1e-6
PR=[5,7,11,13,17,19,23,29,31]
rho31=np.ones(n+1); big=np.ones(n+1)
sieve=np.ones(n+1,bool)
for p in range(5,n+1):
    pass
# primes up to n
isp=np.ones(n+1,bool); isp[:2]=False
for i in range(2,int(n**.5)+1):
    if isp[i]: isp[i*i::i]=False
for p in np.nonzero(isp)[0]:
    if p<5: continue
    if p<=31: rho31[p::p]*=(1-1/p)
    else: big[p::p]*=(1-1/p)
x=np.arange(n+1)
cert=np.where(big<0.9,0.5,np.maximum(0.5,0.9*rho31))
units=x[(x>0)&(x%2==1)&(x%3!=0)]; T=x[(x>0)&(x%6==3)]
# model
import itertools
sig=[]
for bits in itertools.product((0,1),repeat=9):
    d=1.0;r=1.0
    for p,b in zip(PR,bits):
        d*=(1/p if b else 1-1/p)
        if b: r*=1-1/p
    sig.append((max(0.5,0.9*r),d))
sig.sort()
V=np.array([0.5]+[v for v,_ in sig])
def model(total,c):
    C=np.cumsum(np.array([6*eps+c/q]+[total*d for _,d in sig])); return C
for name,pop,total,c in (('units',units,2.0,533),('T',T,1.0,799)):
    C=model(total,c); vals=np.sort(cert[pop])
    # count(<=y) at y=V_i
    cnt=np.searchsorted(vals,V,side='right')
    slack=q*C-cnt
    # rank domination: i-th smallest >= V[min{idx: q*C>=i}]
    i=np.arange(1,len(vals)+1)
    Qi=V[np.minimum(np.searchsorted(q*C,i,side='left'),len(V)-1)]
    viol=(vals<Qi-1e-12).sum()
    # also without atoms to see necessity
    C0=model(total,0); cnt0=slack_min0=(q*np.cumsum(np.array([6*eps]+[total*d for _,d in sig]))-cnt).min()
    print(f"n={n} {name}: N={len(vals)}, min_y (qF(y)-N(y)) with atoms = {slack.min():.2f} (>=0 required); rank-domination violations {viol}; without CRT atom min slack = {cnt0:.2f}")
