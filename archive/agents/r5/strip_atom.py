# Exact (Fraction) CONTINUUM margin of the pointwise strip model, two-parameter version.
# U-list: lowest kU of the unit population (mass 2 + atom), LB = 3*Q(s)Q(kU-s) ; T-list: lowest (1-kT) of T population, LB = 2*Q(s)Q(1-kT-s).
# margin = inf_v ( v - Mass(v) ), Mass(v)= total weight (in q-units) of pairs with LB<=v ; two pairs per unit s.
import itertools, sys
from fractions import Fraction as Fr
from bisect import bisect_right
ETA=Fr(1,10); EPS=Fr(61,10**7)      # atom 6*EPS at rho=1/2 in BOTH populations; EPS >= eps_tail(4.6323e-6)+f(1/2)(1.4513e-6)
PR=[5,7,11,13,17,19,23,29,31]
Mp=1
for p in PR: Mp*=p
sig={}
for bits in itertools.product((0,1),repeat=len(PR)):
    dn=Fr(1); rn=Fr(1)
    for p,b in zip(PR,bits):
        if b: dn*=Fr(1,p); rn*=Fr(p-1,p)
        else: dn*=Fr(p-1,p)
    v=max(Fr(1,2),(1-ETA)*rn); sig[v]=sig.get(v,0)+dn
vals=sorted(sig); 
def pop(total,atom=None):
    atom=6*EPS if atom is None else atom; V=[Fr(1,2)]+vals; C=[atom]; 
    # merge the atom with the first class if same value (it is the same value 1/2): keep separate, harmless
    acc=atom
    for v in vals: acc+=total*sig[v]; C.append(acc)
    return V,C
import os
q0=Fr(118539,2)   # q at n0=355617 is 59269.5
cU=Fr(533); cT=Fr(799)       # ceil((2/3)*799), 799 : CRT cumulative error bounds (units / T)
UV,UC=pop(2,6*EPS+cU/q0); TV,TC=pop(1,6*EPS+cT/q0)
K_U=len(set(UV)); 
def Q(V,C,s):
    i=bisect_right(C,s)
    return V[min(i,len(V)-1)]
def pieces(V,C,W,mult):
    """list of (LB, mass) for window [0,W] of population (V,C); mult = 3 (links) or 2 (E-demands)"""
    if W<=0: return []
    half=W/2
    bps={Fr(0),half}
    for c in C:
        if 0<c<half: bps.add(c)
        if half<c<W: bps.add(W-c)
    bps=sorted(bps); out=[]
    for a,b in zip(bps,bps[1:]):
        mid=(a+b)/2
        out.append((mult*Q(V,C,mid)*Q(V,C,W-mid),2*(b-a)))
    return out
def margin(kU,kT):
    L=pieces(UV,UC,kU,3)+pieces(TV,TC,1-kT,2)
    if not L: return None
    L.sort(); cum=Fr(0); best=None; i=0
    while i<len(L):
        v=L[i][0]
        while i<len(L) and L[i][0]==v: cum+=L[i][1]; i+=1
        m=v-cum
        if best is None or m<best[0]: best=(m,v,cum)
    return best
if __name__=="__main__":
    g=Fr(1,200)
    res={}
    for i in range(0,201):
        kU=i*g
        for dT in (0,1):
            kT=kU+dT*g
            if kT>1: continue
            m=margin(kU,kT)
            res[(i,dT)]=m
    worst=min((m[0],k) for k,m in res.items() if m)
    print("distinct cert values in U pop:",K_U)
    print("min continuum margin over grid (kU=i/200, kT=kU+dT/200): %.6f at (i,dT)=%s"%(float(worst[0]),worst[1]), "exact",worst[0])
    for dT in (0,1):
        w=min((m[0],k) for k,m in res.items() if m and k[1]==dT); print(" dT=%d: min %.6f at i=%d"%(dT,float(w[0]),w[1][0]))
    # a few values
    for i in (0,1,5,20,47,100,150,190,200):
        for dT in (0,1):
            if (i,dT) in res and res[(i,dT)]: print(i,dT,"%.5f"%float(res[(i,dT)][0]))
