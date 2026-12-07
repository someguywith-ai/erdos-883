# L14: random test of the EXACT Lean formulation CellLemmaL (bulk shape) in AsymSpec.lean.
# count_real(v) < q*(l/M)*#model_pairs(v) + q*(l/M) + RUNS(v) + E   for every v.
import random, sys
from fractions import Fraction as F
def ilIdx(L,k): return L-1-k//2 if k%2==0 else k//2
def runs(pairs_ok):  # pairs_ok: list of bools for pair index a; chains by parity
    r=0
    for par in (0,1):
        prev=False
        for a in range(par,len(pairs_ok),2):
            if pairs_ok[a] and not prev: r+=1
            prev=pairs_ok[a]
    return r
def trial(E, rng, mode):
    M=rng.randint(2,10)
    q=F(rng.randint(3,60),rng.randint(1,4))
    l=F(M,q)+F(rng.randint(0,40),rng.randint(1,10))/q   # lq >= M
    Nmax=int(l*q)+1
    N=rng.randint(2,Nmax) if mode!='max' else Nmax
    # random monotone step g on [0,l]
    nb=rng.randint(1,6); bps=sorted(F(rng.randint(0,1000),1000)*l for _ in range(nb))
    vals=sorted(F(rng.randint(50,100),100) for _ in range(nb+1))
    def g(s):
        i=0
        while i<nb and bps[i]<=s: i+=1
        return vals[i]
    if rng.random()<0.5: Lam=lambda x:x
    else:
        th=sorted(F(rng.randint(25,100),100) for _ in range(4)); 
        Lam=lambda x: sum(1 for t in th if t<=x)
    z=[g(l-F(N-1-r)/q) for r in range(N)]
    if mode=='pert':
        for r in range(N):
            if rng.random()<0.3: z[r]=z[r]+F(rng.randint(0,20),100)
        for r in range(1,N): z[r]=max(z[r],z[r-1])
    c=[g(F(a)*l/M) for a in range(M)]
    real=[Lam(z[ilIdx(N,i)]*z[ilIdx(N,i+1)]) for i in range(N-1)]
    model=[Lam(c[ilIdx(M,a)]*c[ilIdx(M,a+1)]) for a in range(M-1)]
    worst=None
    for v in set(real)|set(model):
        cr=sum(1 for x in real if x<=v)
        ok=[x<=v for x in model]
        rhs=q*(l/M)*sum(ok)+q*(l/M)+runs(ok)+E
        d=cr-rhs
        if worst is None or d>worst[0]: worst=(d,dict(M=M,q=q,l=l,N=N,v=v,cr=cr,rhs=rhs))
    return worst
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
for E in (2,1,0):
    mx=None; viol=0
    for t in range(20000):
        w=trial(E,rng,rng.choice(['eq','max','pert']))
        if w and w[0]>=0: viol+=1
        if w and (mx is None or w[0]>mx[0]): mx=w
    print('E=',E,'violations',viol,'max lhs-rhs',float(mx[0]),mx[1] if mx[0]>=0 else '')
