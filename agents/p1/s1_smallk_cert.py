#!/usr/bin/env python3
"""S1: exact (Fraction) continuum margin of the T-only interleave list used for the regime 1<=k<kappa_max*q.
Model: T population with CRT atom a_T = 6*EPS + cT/q at value 1/2 (same as r5/strip_atom.py, r6/cert_atoms.py).
Window of quantile positions [top-l, top] (q-units); pairs A_i=x_i x_{N+1-i}, B_i=x_i x_{N-i} ; LB = 2*phi(s)*q - D_E - e,
phi(s)=Q(top-l+s) Q(top-s), s in (0,l/2], weight 2 ds.  M(top,l) = inf_v ( v - Mass(v) ).
usage: smallk_cert.py n [kmax=1/20] [g=1/200] [cT=799]"""
import sys, itertools
from fractions import Fraction as Fr
from bisect import bisect_right
NN=int(sys.argv[1]); KMAX=Fr(sys.argv[2]) if len(sys.argv)>2 else Fr(1,20)
G=Fr(sys.argv[3]) if len(sys.argv)>3 else Fr(1,200); cT=Fr(sys.argv[4]) if len(sys.argv)>4 else Fr(799)
ETA=Fr(1,10); EPS=Fr(61,10**7); q=Fr(NN,6)
PR=[5,7,11,13,17,19,23,29,31]; Mp=1
for p in PR: Mp*=p
sig={}
for bits in itertools.product((0,1),repeat=len(PR)):
    dn=Fr(1); rn=Fr(1)
    for p,b in zip(PR,bits):
        if b: dn*=Fr(1,p); rn*=Fr(p-1,p)
        else: dn*=Fr(p-1,p)
    v=max(Fr(1,2),(1-ETA)*rn); sig[v]=sig.get(v,0)+dn
vals=sorted(sig)
atom=6*EPS+cT/q
TV=[Fr(1,2)]+vals; TC=[atom]; acc=atom
for v in vals: acc+=sig[v]; TC.append(acc)
assert acc==1+atom
JT=len(set(TC))          # number of jump points of Q  (discretisation constant of Lemma 1.8: J+2)
def Q(s):
    return TV[min(bisect_right(TC,s),len(TV)-1)]
def margin(top,l):
    if l<=0: return None
    lam=top-l; half=l/2; bps={Fr(0),half}
    for c in TC:
        if lam<c<lam+half: bps.add(c-lam)
        if lam+half<c<top: bps.add(top-c)
    bps=sorted(bps); L=[]
    for a,b in zip(bps,bps[1:]):
        mid=(a+b)/2; L.append((2*Q(lam+mid)*Q(top-mid),2*(b-a)))
    L.sort(); cum=Fr(0); best=None; i=0
    while i<len(L):
        v=L[i][0]
        while i<len(L) and L[i][0]==v: cum+=L[i][1]; i+=1
        if best is None or v-cum<best[0]: best=(v-cum,v,cum)
    return best
if __name__=="__main__":
    tops=[]; t=Fr(1)
    while t>=1-KMAX-2*G: tops.append(t); t-=G
    worst=None; rows=[]
    for top in tops:
        wt=None; l=G
        while l<=top:
            m=margin(top,l)
            if wt is None or m[0]<wt[0]: wt=(m[0],l,m[1])
            l+=G
        rows.append((top,wt)); 
        if worst is None or wt[0]<worst[0]: worst=(wt[0],top,wt[1],wt[2])
    print(f"n={NN} q={float(q):.2f} atom_T={float(atom):.5f} J_T={JT} kmax={float(KMAX)} g={float(G)}")
    for top,wt in rows: print(f"  top={float(top):.3f}: min over l of M = {float(wt[0]):.6f} at l={float(wt[1]):.3f} (LB level {float(wt[2]):.4f})")
    print(f"WORST M_T = {worst[0]} = {float(worst[0]):.8f} at top={float(worst[1])}, l={float(worst[2])}")
