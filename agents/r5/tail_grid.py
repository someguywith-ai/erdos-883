import numpy as np, math
beta=1.46e-6
def chk(n,W):
    q=n/6; e=4.0**W
    d0=0.5*(2*n*beta)**(-1/70)
    s=np.exp(np.linspace(math.log(d0*1.0000001),math.log(0.4999999),200000))
    B=beta*(2*s)**70
    ell=2*q*s**2-12*q*B-e
    cnt=24*q*B
    return float((ell-cnt).min()), float(ell.min()), d0
for n,W in [(37182145,7),(10**8,7),(10**9,8),(10**12,10),(10**20,15),(10**50,35)]:
    # W upper bound: use true W_max approx via crude (primes>=5 product<=n)
    pr=1;w=0
    for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]:
        if pr*p<=n: pr*=p; w+=1
    m,l,d0=chk(n,w)
    print(f"n={n:.1e} W={w} delta0={d0:.4f}  min(ell-cnt)={m:.3e} (>=0 ok: {m>=0})  min ell={l:.3e} (>= 1?)")
