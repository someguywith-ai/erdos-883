import sys, random, numpy as np
sys.path.insert(0,'/home/user/erdos883/agents/t3')
import pipeline as P
O=P.OMEGA; R=P.RHO
def slack_tier1(ctx,k,r):
    """rho-only LB (tier1 formula, tlink on, EXTRA=0), best j per m, min over all m; U=ctx.U[:k], deleted T = last r of ctx.Tord"""
    n=ctx.n; D=k-1-r; DE=min(D,ctx.nE); worst=10**9
    for m in range(1,ctx.q+1):
        best=-10**9
        for j in range(1,k+1):
            t=m+1-j; TA=ctx.nT-r
            if t<0 or t>TA: continue
            lbs=[]
            if j>=2:
                B=P.interleave(ctx.U[k-j:k]); a,b=B[:-1],B[1:]
                rr=R[a]*R[b]; w=O[a]+O[b]
                lb=np.floor(np.maximum(n*rr/2-2.0**w-D,0)+np.maximum(ctx.nT*rr-2.0**w-r-t,0))
                lbs.append(lb)
            if t>=2:
                blk=ctx.Tord[ctx.nT-r-t:ctx.nT-r]; B=P.interleave(blk); a,b=B[:-1],B[1:]
                rr=R[a]*R[b]; w=O[a]+O[b]
                lbs.append(np.floor(np.maximum(ctx.nE*rr-2.0**(w+1)-DE,0)))
            if not lbs: best=10**9; break
            LB=np.sort(np.concatenate(lbs)); s=np.arange(1,len(LB)+1)
            best=max(best,int((LB-s).min()))
        worst=min(worst,best)
    return worst
rnd=random.Random(3)
for n in (100,200):
    ctx=P.Ctx(n); N=ctx.N
    for k in (N//4,N//2,N-2):
        for r in (0,(k-1)//2,min(k-1,ctx.nT)):
            base=slack_tier1(ctx,k,r)
            ordU=[int(x) for x in ctx.U]; ordT=[int(x) for x in ctx.Tord]
            lowest=base
            for trial in range(40):
                U=set(rnd.sample(ordU,k)) if trial%2 else set(ordU[:k])
                if trial%2==0:   # perturb the rho-ordered set
                    for _ in range(rnd.randint(1,4)):
                        a=rnd.choice(sorted(U)); b=rnd.choice(ordU)
                        if b not in U: U.remove(a); U.add(b)
                Td=set(rnd.sample(ordT,r)) if trial%3==0 else set(ordT[ctx.nT-r:]) if r else set()
                c=P.with_sets(ctx,U,Td); c.U=c.U  # sorted by rho asc
                lowest=min(lowest,slack_tier1(c,k,r))
            print(n,k,r,"rho-ordered tier1 slack",base,"min over 40 other configs",lowest, "VIOLATION" if lowest<base else "")
