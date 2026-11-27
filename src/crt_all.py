from math import prod
from sympy import primerange
import numpy as np
# (b) rigorous improved CRT bound for what the certification actually needs: cumulative counts over UP-closed
#     families F_y = {S : rho(S) <= y}.  count = sum_T theta_T * c_T,  c_T = sum_{S subset T, S in F}(-1)^{|T-S|}
def crt_bound(P0):
    PR=list(primerange(5,P0+1)); K=len(PR)
    r=[1-1/p for p in PR]
    rhoS=np.array([prod(r[i] for i in range(K) if m>>i&1) for m in range(1<<K)])
    ys=np.unique(rhoS); best=0
    for y in ys:
        f=(rhoS<=y+1e-15).astype(np.int64)
        # Mobius transform over subset lattice: c_T = sum_{S subset T} (-1)^{|T|-|S|} f(S)
        c=f.copy()
        for i in range(K):
            bit=1<<i
            idx=np.arange(1<<K); hi=idx[(idx&bit)!=0]
            c[hi]-=c[hi^bit]
        best=max(best,int(np.abs(c).sum()))
    return K,best
for P0 in (29,31,43):
    K,b=crt_bound(P0)
    print(f"P0={P0}: K={K}, max_y sum_T|c_T| = {b}   vs 3^K={3**K}, 2^K={2**K};  rigorous cumulative CRT error <= (2/3)*{b} (units), 1*{b} (T)")
