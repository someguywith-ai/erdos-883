# Q2: W(n), W2(n) breakpoints from scratch.
# W(n)=max k: p1*..*pk<=n (primes>=5).  W2(n)=max #distinct primes>=5 of a*b, a,b<=n  = max k s.t. first k primes>=5
# split into two groups each with product<=n (exchange argument). Breakpoint n_k = min over 2-partitions of max(prodA,prodB).
import itertools, math
P=[p for p in range(5,200) if all(p%d for d in range(2,int(p**.5)+1))]
for k in range(1,16):
    pr=P[:k]; tot=math.prod(pr); best=None
    for mask in range(1<<(k-1)):          # p1 fixed in group B (symmetry)
        a=1
        for i in range(k-1):
            if mask>>i&1: a*=pr[i+1]
        m=max(a,tot//a)
        if best is None or m<best: best=m
    print(f"W2>={k:2d} first at n={best:>16,d}   W>={k:2d} first at n={math.prod(P[:k]):>22,d}")
# brute-force W2 at small n via all a,b<=n coprime to 6 (sanity)
def om(x): return {p for p in P if x%p==0}
for n in [1000,5005,10000,33648,33649,40000]:
    U=[x for x in range(1,n+1) if math.gcd(x,6)==1]
    # restrict to squarefree with many primes for speed
    S=[x for x in U if len(om(x))>=1]
    best=max(len(om(a)|om(b)) for a in S[-0:] for b in [max(S,key=lambda y:len(om(y)))] ) # quick lower bound
    best2=0
    rad=[x for x in U if all(x%(p*p) for p in P if p*p<=x)]
    bylen={}
    for x in rad: bylen.setdefault(len(om(x)),[]).append(x)
    cand=[x for L in sorted(bylen)[-3:] for x in bylen[L]]
    for a in cand:
        oa=om(a)
        for b in cand:
            v=len(oa|om(b))
            if v>best2: best2=v
    print("brute W2(%d) >= %d (pairs among top-omega squarefree units)"%(n,best2))
