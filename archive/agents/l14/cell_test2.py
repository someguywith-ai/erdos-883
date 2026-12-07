# L14: random test of the EXACT Lean formulation CellLemmaEnds (explicit shapes B and F, both
# orientations) in AsymSpec.lean, with E given on the command line.
import random, sys
from fractions import Fraction as F
def ilIdx(L,k): return L-1-k//2 if k%2==0 else k//2
def IL(x): return [x[ilIdx(len(x),k)] for k in range(len(x))]
def trial(E, rng, mode, Dfac):
    M=rng.randint(2,10)
    q=F(rng.randint(3,60),rng.randint(1,4))
    l=F(M,q)+F(rng.randint(0,40),rng.randint(1,10))/q
    Nmax=int(l*q)+1
    N=rng.randint(2,Nmax) if mode!='max' else Nmax
    nb=rng.randint(1,6); bps=sorted(F(rng.randint(0,1000),1000)*l for _ in range(nb))
    vals=sorted(F(rng.randint(50,100),100) for _ in range(nb+1))
    def g(s):
        i=0
        while i<nb and bps[i]<=s: i+=1
        return vals[i]
    if rng.random()<0.5: Lam=lambda x:x
    else:
        th=sorted(F(rng.randint(25,100),100) for _ in range(4)); Lam=lambda x: sum(1 for t in th if t<=x)
    z=[g(l-F(N-1-r)/q) for r in range(N)]
    if mode=='pert':
        for r in range(N):
            if rng.random()<0.3: z[r]=z[r]+F(rng.randint(0,20),100)
        for r in range(1,N): z[r]=max(z[r],z[r-1])
    c=[g(F(a)*l/M) for a in range(M)]
    bridge=rng.random()<0.5; orient=rng.random()<0.5
    am=F(rng.randint(50,100),100); ar=am+F(rng.randint(0,10),100)*(rng.random()<0.5)
    if bridge:
        ri=z[:-1]; mi=c[:-1]; br=z[-1]; bm=c[-1]
    else:
        ri=z; mi=c; bm=F(rng.randint(50,100),100); br=bm+F(rng.randint(0,10),100)*(rng.random()<0.5)
    Ri=IL(ri); Mi=IL(mi)
    if orient: Ri=Ri[::-1]; Mi=Mi[::-1]
    rl=[ar]+Ri+[br]; ml=[am]+Mi+[bm]
    real=[Lam(rl[i]*rl[i+1]) for i in range(len(rl)-1)]
    model=[Lam(ml[i]*ml[i+1]) for i in range(len(ml)-1)]
    Lm=len(model); w=l/M; D=(2 if bridge else 1)*w
    worst=None
    for v in set(real)|set(model):
        cr=sum(1 for x in real if x<=v)
        mass=0; ends=0; ok=[]
        for i,x in enumerate(model):
            if i==0 or i==Lm-1: ends+= (x<=v)
            else: ok.append(x<=v); mass+= w*q*(x<=v)
        r=0
        for par in (0,1):
            prev=False
            for a in range(par,len(ok),2):
                if ok[a] and not prev: r+=1
                prev=ok[a]
        rhs=mass+ends+q*D+r+E
        d=cr-rhs
        if worst is None or d>worst[0]: worst=(d,dict(M=M,q=q,l=l,N=N,v=v,cr=cr,rhs=rhs,bridge=bridge,orient=orient))
    return worst
rng=random.Random(int(sys.argv[1]))
for E in (1,0):
    mx=None; viol=0
    for t in range(int(sys.argv[2])):
        w=trial(E,rng,rng.choice(['eq','max','pert']),1)
        if w[0]>=0: viol+=1
        if mx is None or w[0]>mx[0]: mx=w
    print('E=',E,'violations',viol,'max lhs-rhs',float(mx[0]),mx[1] if mx[0]>=0 else '')
