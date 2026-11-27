#!/usr/bin/env python3
"""O3: exact (Fraction) re-derivation of R5's strip theorem for n >= 82,558.
usage: strip_o3.py margin n            -> M_s(q) = min continuum strip margin, kappa_T - kappa_U in {0,g,2g}
       strip_o3.py defect n            -> defect-existence slack (TU / UU) over all kappa' in (0,1]
       strip_o3.py ineq n              -> full inequality (3.1') at n
       strip_o3.py boxes               -> enumerate the strip boxes of the S2/R6 grid and max D/q in them
Population model = R6/S2 (P0=31, eta=1/10, atoms aU=6eps+533/q, aT=6eps+799/q at value 1/2), quantile = LEFT inverse."""
import sys, itertools
from fractions import Fraction as Fr
from bisect import bisect_left
ETA=Fr(1,10); EPS=Fr(61,10**7); cU=533; cT=799; g=Fr(1,200); H=Fr(1,20)
PR=[5,7,11,13,17,19,23,29,31]; Mp=1
for p in PR: Mp*=p
sig={}
for bits in itertools.product((0,1),repeat=len(PR)):
    dn=1; rn=1
    for p,b in zip(PR,bits):
        dn*= 1 if b else p-1; rn*= (p-1) if b else p
    v=max(Fr(1,2),(1-ETA)*Fr(rn,Mp)); sig[v]=sig.get(v,0)+Fr(dn,Mp)
assert sum(sig.values())==1
vals=sorted(sig)
def pop(total,atom):
    V=[Fr(1,2)]+vals; acc=atom; C=[acc]
    for v in vals: acc+=total*sig[v]; C.append(acc)
    return V,C
def Q(V,C,s):  # left inverse min{y: F(y)>=s}
    return V[min(bisect_left(C,s),len(V)-1)]
def njumps(V,C):  # number of discontinuities of Q on (0, total) = distinct values - 1
    return len(set(V))-1
def pieces(V,C,W,mult):
    if W<=0: return []
    half=W/2; bps={Fr(0),half}
    for c in C:
        if 0<c<half: bps.add(c)
        if half<c<W: bps.add(W-c)
    bps=sorted(bps); out=[]
    for a,b in zip(bps,bps[1:]):
        mid=(a+b)/2; out.append((mult*Q(V,C,mid)*Q(V,C,W-mid),2*(b-a)))
    return out
def setup(n):
    q=Fr(n,6); UV,UC=pop(2,6*EPS+Fr(cU)/q); TV,TC=pop(1,6*EPS+Fr(cT)/q); return q,UV,UC,TV,TC
def margin(P,kU,kT):
    q,UV,UC,TV,TC=P
    L=pieces(UV,UC,kU,3)+pieces(TV,TC,1-kT,2)
    if not L: return None
    L.sort(); cum=Fr(0); best=None; i=0
    while i<len(L):
        v=L[i][0]
        while i<len(L) and L[i][0]==v: cum+=L[i][1]; i+=1
        m=v-cum
        if best is None or m<best: best=m
    return best
def Ms(n,verbose=False):
    P=setup(n); worst=None
    for i in range(0,201):
        kU=i*g
        for d in (0,1,2):
            kT=kU+d*g
            if kT>1: continue
            m=margin(P,kU,kT)
            if m is None: continue
            if worst is None or m<worst[0]: worst=(m,i,d)
    return worst
def W2(n):
    P=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]; best=0
    def rec(i,pa,pb,cnt):
        nonlocal best
        best=max(best,cnt)
        if i==len(P): return
        p=P[i]
        if pa*p<=n: rec(i+1,pa*p,pb,cnt+1)
        if pb*p<=n: rec(i+1,pa,pb*p,cnt+1)
        if pa*p>n and pb*p>n: return   # larger primes cannot fit either
    rec(0,1,1,0); return best
def Wn(n):
    pr=1;w=0
    for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53]:
        if pr*p<=n: pr*=p; w+=1
        else: break
    return w
def e_of(n): return min(2**W2(n),4**Wn(n))
def defect(n,eq=None):
    """min over kappa' in (0,1] of max(TU slack, UU slack) in q-units, and min UU slack on kappa' in [19/20,1].
       TU slack = Q_U(k) - k - e/(2q) ; UU slack = k - 2(1-Q_U(k)) - (e+3)/q."""
    q,UV,UC,TV,TC=setup(n); e=Fr(e_of(n)) if eq is None else eq*q
    # pieces of Q_U on (0,1]: Q constant = V[i] on (C[i-1], C[i]]
    bps=[Fr(0)]+[c for c in UC if 0<c<1]+[Fr(1)]
    bps=sorted(set(bps)); worst=None; worstUU=None
    for a,b in zip(bps,bps[1:]):
        v=Q(UV,UC,(a+b)/2)
        tu=lambda k: v-k-e/(2*q); uu=lambda k: k-2*(1-v)-(e+3)/q
        # on (a,b]: tu decreasing, uu increasing; min of max at crossing or endpoints
        cand=[b, a]
        kc=(v + 2 - 2*v + e/(2*q) - 0)  # placeholder
        # crossing: v-k-e/2q = k-2+2v-(e+3)/q  => k = (2 - v + (e+3)/q - e/(2q))/2
        kx=(2 - v + (e+3)/q - e/(2*q))/2
        if a<kx<b: cand.append(kx)
        m=min(max(tu(k),uu(k)) for k in cand)   # max(tu,uu) is convex piecewise-linear on the piece -> min at kink/endpoint
        if worst is None or m<worst[0]: worst=(m,a,b,v)
        if b>Fr(19,20):
            lo=max(a,Fr(19,20)); mu=uu(lo)
            if worstUU is None or mu<worstUU[0]: worstUU=(mu,lo,v)
    return worst,worstUU
def ineq(n,verbose=True):
    q,UV,UC,TV,TC=setup(n); e=e_of(n)
    JU=njumps(UV,UC); JT=njumps(TV,TC); Ddisc=JU+JT+4
    ms=Ms(n); M=ms[0]
    tau=Fr(34831,10**9)   # 24*eps2, eps2=1.4513e-6
    sO=10
    D=q/20
    Delta0=M*q-Ddisc-e-D
    s=2*g*q+3+sO          # e_U+e_T < 2gq+3 extras pairs + s_O special demands
    I=q/2-D-e
    lhs1=Delta0-(s+tau*q); lhs2=I-(s+tau*q)
    dw,duu=defect(n)
    ok = lhs1>=0 and lhs2>=0 and dw[0]>0 and duu[0]>0
    if verbose:
        print(f"n={n} q={float(q):.3f} e={e} JU={JU} JT={JT} Ddisc={Ddisc}")
        print(f"  M_s = {M} = {float(M):.6f} at kU={ms[1]}/200, kT-kU={ms[2]}g")
        print(f"  Delta0'/q = {float(Delta0/q):.6f}; (s+tau q)/q = {float((s+tau*q)/q):.6f}; slack (3.1a) = {float(lhs1):.2f} = {float(lhs1/q):.5f} q")
        print(f"  I/q = {float(I/q):.5f}; slack (3.1b) = {float(lhs2/q):.5f} q")
        print(f"  defect: min_k max(TU,UU) = {float(dw[0]):.5f} on piece ({float(dw[1]):.4f},{float(dw[2]):.4f}] Q={float(dw[3]):.4f}; min UU on [0.95,1] = {float(duu[0]):.5f}")
        print(f"  ALL OK: {ok}")
    return ok,lhs1,M
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='margin':
        n=int(sys.argv[2]); w=Ms(n); print(n,w[0],float(w[0]),w[1],w[2])
    elif mode=='defect':
        n=int(sys.argv[2]); print(defect(n))
    elif mode=='ineq':
        for a in sys.argv[2:]: ineq(int(a))
    elif mode=='boxes':
        out=[]; a=Fr(0)
        while a<2:
            if a>0:
                b=Fr(0)
                while b<min(a+H,1):
                    c=Fr(0)
                    while c<1:
                        kl=a; kh=a+H; rh=min(b+H,kh,Fr(1)); muh=c+H
                        jlo0=max(Fr(0),muh-(1-rh)); jhi0=min(kl,muh)
                        if jhi0<jlo0: out.append((a,b,c,kh-b))
                        c+=H
                    b+=H
            a+=H
        print(len(out),"strip boxes:",[(str(a),str(b),str(c)) for a,b,c,_ in out])
        print("max (kappa_hi - rho_lo) over strip boxes:",max(d for *_,d in out), " all have b==a:",all(a==b for a,b,_,_ in out)," all c=19/20:",all(c==Fr(19,20) for _,_,c,_ in out))
