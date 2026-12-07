# hill-climbing adversary vs the pipeline (actual sets, not rho-ordered): is rho-ordered adversary really worst?
import pipeline as P, sys, json
res=[]
for n in (48,60,72,100,150,200,300):
    ctx=P.Ctx(n); kmin=max(2,P.U2(n)//4+1); N=ctx.N
    ks=sorted(set([2,3,4,kmin+0,max(2,N//8),N//4,N//3,N//2,2*N//3,N-2,N-1,N]))
    ks=[k for k in ks if kmin<=k<=N]
    worst_ord=10**9; worst_adv=10**9; arg=None
    for k in ks:
        for r in sorted(set([0,1,(k-1)//2,k-1])):
            if r>min(k-1,ctx.nT): continue
            b,a=P.adversary_search(n,k,r,steps=150,seed=k*7+r)
            worst_ord=min(worst_ord,b)
            if a<worst_adv: worst_adv=a; arg=(k,r)
    row=dict(n=n,worst_rho_ordered=worst_ord,worst_after_hillclimb=worst_adv,at=arg)
    print(row,flush=True); res.append(row)
