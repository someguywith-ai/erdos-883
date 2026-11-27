"""Exhaustive (up to twins) over the family of A with |A| = f(n)+1 containing ALL even numbers
except at most DROP of them; the odd part (odd multiples of 3 and units) is arbitrary. This covers
the regimes the proof treats as hardest (kappa = units/q from 0 to 2, rho_T = deleted T / q from 0 to 1).
Monotone pruning: a branch is closed once its partial set has C_{2m+1} for every pending m."""
import sys, time, itertools
from cyc import rad, f, has_cycle_classes
def run(n, DROP):
    cls={}
    for x in range(1,n+1): cls.setdefault(rad(x),[]).append(x)
    ev=[r for r in cls if r%2==0]; od=sorted([r for r in cls if r%2==1], key=lambda r:-len(cls[r]))
    target=f(n)+1; ms=list(range(1,n//6+1))
    E=sum(len(cls[r]) for r in ev)
    fails=[]; st={'checks':0,'leaves':0}
    def check(cl,pending):
        rr=[r for r in cl if cl[r]>0]; cc=[cl[r] for r in rr]
        out=[]
        for m in pending:
            st['checks']+=1
            if not has_cycle_classes(rr,cc,2*m+1): out.append(m)
        return out
    for d in range(DROP+1):
        for rem in itertools.combinations_with_replacement(sorted(ev), d):
            cl={r:len(cls[r]) for r in ev}
            ok=True
            for r in rem:
                cl[r]-=1
                if cl[r]<0: ok=False
            if not ok: continue
            sizes=[len(cls[r]) for r in od]
            suffix=[0]*(len(od)+1)
            for i in range(len(od)-1,-1,-1): suffix[i]=suffix[i+1]+sizes[i]
            def dfs(i,tot,pending):
                if tot+suffix[i]<target: return
                if tot==target or i==len(od):
                    st['leaves']+=1
                    p=check(cl,pending)
                    if p: fails.append((rem,{r:c for r,c in cl.items() if r%2 and c},p))
                    return
                pending=check(cl,pending)
                if not pending: return
                for c in range(min(sizes[i],target-tot),-1,-1):
                    cl[od[i]]=c
                    dfs(i+1,tot+c,pending)
                cl[od[i]]=0
            dfs(0,E-d,ms)
    return fails,st
if __name__=='__main__':
    lo,hi,DROP=map(int,sys.argv[1:4])
    for n in range(lo,hi+1):
        t=time.time(); F,st=run(n,DROP)
        print(n,'f+1=',f(n)+1,'m<=',n//6,'fails',len(F),F[:2],st,round(time.time()-t,1),flush=True)
