# O1 independent integer-level test of S2's Cell Lemma (agents/s2/GAPS.md s1).
# Worst admissible real list: interior element i (1..Nr) has value V[c(i)], c(i)=ceil(i*K/Nr) (K model cells), i.e. exactly
# the lower-end cell value (any larger admissible values only lower every real pair => fewer real pairs below any threshold).
# Real path = [eL] + interleave(y) + [eR];  model path = [eL] + iseq(V) + [eR], interior pair weight w, end pairs weight 1.
# Report X = max over ALL thresholds v (union of real and model pair values) of real(v) - model(v) - deficit - RUNS(v),
# deficit = 2N/M (bridge: Nr=N-1 interior, K=M-1 cells, top real = V_M) or N/M (T family: Nr=N, K=M).
# S2 claims the total (both families) is <= C0 = 6.
import random, sys, math
from fractions import Fraction as F
def iseq(x):
    n=len(x); s=[None]*n; s[0::2]=x[::-1][:(n+1)//2]; s[1::2]=x[:n//2]; return s
def tags(K):
    # model interior pair index p (0..K-2) -> (chain, class)
    return [(p%2,p//2) for p in range(K-1)]
def runs_at(vals_by_chain,v):
    r=0
    for ch in vals_by_chain:
        prev=False
        for x in ch:
            inn=x<=v
            if inn and not prev: r+=1
            prev=inn
    return r
def one(Vcells,N,M,fam,eL,eR,lbmap,ymode='worst',rng=None):
    if fam=='T':
        K=M; Nr=N; V=Vcells; defi=F(N,M)
    else:
        K=M-1; Nr=N-1; V=Vcells[:-1]; defi=F(2*N,M); eR=Vcells[-1]   # bridge end = top cell (real top >= V_M)
    y=[V[-(-i*K//Nr)-1] for i in range(1,Nr+1)]
    if ymode=='rand':   # random admissible raise, keep sorted
        y=sorted(v*(1+F(rng.randint(0,3),100)) if rng.random()<0.3 else v for v in y)
    rp=[eL]+iseq(y)+[eR]; real=[lbmap(rp[i]*rp[i+1]) for i in range(len(rp)-1)]
    mp=[eL]+iseq(V)+[eR]; mod=[lbmap(mp[i]*mp[i+1]) for i in range(len(mp)-1)]
    w=F(N,M); mw=[1]+[w]*(len(mod)-2)+[1]
    inter=mod[1:-1]; tg=tags(K); chains=[[],[]]
    for (ch,c),x in zip(tg,inter): chains[ch].append(x)
    ths=sorted(set(real)|set(mod))
    rs=sorted(real); best=None; arg=None
    import bisect
    for v in ths:
        rc=bisect.bisect_right(rs,v)
        mc=sum(wt for x,wt in zip(mod,mw) if x<=v)
        X=rc-mc-defi-runs_at(chains,v)
        if best is None or X>best: best=X; arg=v
    return best
def stepV(M,rng,levels):
    vals=sorted(F(rng.randint(50,100),100) for _ in range(levels))
    cuts=sorted(rng.randint(0,M) for _ in range(levels-1))
    V=[]; li=0
    for c in range(M):
        while li<len(cuts) and c>=cuts[li]: li+=1
        V.append(vals[li])
    return V
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 3)
    trials=int(sys.argv[2]) if len(sys.argv)>2 else 300
    worst={'T':None,'B':None}; tot=None
    maps=[lambda x:x, lambda x:max(3*x-F(13,20),F(0))+max(x-F(1,2),F(0)), lambda x:2*x-F(13,20)]
    for tr in range(trials):
        M=rng.choice([6,10,17,40,200]); N=rng.randint(M,M*rng.choice([1,2,5,30]))
        if M==200: N=rng.randint(200,4000)
        V=stepV(M,rng,rng.choice([2,3,5,12,40]))
        mp=rng.choice(maps); ym=rng.choice(['worst','worst','rand'])
        eL=F(rng.randint(50,100),100); eR=F(rng.randint(50,100),100)
        xT=one(V,N,M,'T',eL,eR,mp,ym,rng); xB=one(V,N,M,'B',eL,None,mp,ym,rng)
        worst['T']=xT if worst['T'] is None else max(worst['T'],xT)
        worst['B']=xB if worst['B'] is None else max(worst['B'],xB)
    print('trials',trials,'max X (real-model-deficit-RUNS) T family:',float(worst['T']),' bridge family:',float(worst['B']),' sum:',float(worst['T']+worst['B']),'(S2 C0=6 covers sum)')

def hill(seed,iters=3000):
    rng=random.Random(seed); best=None
    M=rng.choice([6,8,10,12,20]); N=rng.randint(M,8*M); fam=rng.choice(['T','B'])
    V=stepV(M,rng,4); eL=F(rng.randint(50,100),100); eR=F(rng.randint(50,100),100)
    f=lambda V,N: one(V,N,M,fam,eL,eR,lambda x:x)
    cur=f(V,N)
    for it in range(iters):
        V2=list(V); N2=N
        if rng.random()<0.2: N2=max(M,N+rng.randint(-3,3))
        else:
            c=rng.randrange(M); V2[c]=F(rng.randint(50,100),100); V2.sort()
        x=f(V2,N2)
        if x>=cur: V,N,cur=V2,N2,x
    return cur,fam,M,N
