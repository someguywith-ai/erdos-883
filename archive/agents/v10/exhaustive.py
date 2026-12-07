"""Exhaustive check (up to twin classes): for every A subset [1,n] with |A| = f(n)+1 and every
1<=m<=n/6, G(A) has a C_{2m+1}. DFS over radical classes, choosing counts high-first; a branch is
closed as soon as the partial set already contains C_{2m+1} for all m still pending
(supersets inherit cycles), or cannot reach size f(n)+1."""
import sys, time
from cyc import rad, f, has_cycle_classes
def run(n, mmax=None, extra_m=0):
    cls={}
    for x in range(1,n+1): cls.setdefault(rad(x),[]).append(x)
    rads=sorted(cls, key=lambda r:-len(cls[r]))
    sizes=[len(cls[r]) for r in rads]
    suffix=[0]*(len(rads)+1)
    for i in range(len(rads)-1,-1,-1): suffix[i]=suffix[i+1]+sizes[i]
    target=f(n)+1
    ms=list(range(1,(mmax if mmax is not None else n//6)+1+extra_m))
    stats={'leaves':0,'checks':0}
    fails=[]
    def check(cnt, pending):
        rr=[rads[i] for i in range(len(rads)) if cnt[i]>0]
        cc=[cnt[i] for i in range(len(rads)) if cnt[i]>0]
        out=[]
        for m in pending:
            stats['checks']+=1
            if not has_cycle_classes(rr,cc,2*m+1): out.append(m)
        return out
    cnt=[0]*len(rads)
    def dfs(i,tot,pending):
        if tot+suffix[i]<target: return
        if tot==target or i==len(rads):
            stats['leaves']+=1
            p=check(cnt,pending)
            if p: fails.append(([ (rads[j],cnt[j]) for j in range(len(rads)) if cnt[j]], p))
            return
        # intermediate prune: once enough mass, check if cycles already present
        if tot>=target//2:
            pending=check(cnt,pending)
            if not pending: return
        for c in range(min(sizes[i],target-tot),-1,-1):
            cnt[i]=c
            dfs(i+1,tot+c,pending)
        cnt[i]=0
    dfs(0,0,ms)
    return fails, stats
if __name__=='__main__':
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    extra=int(sys.argv[3]) if len(sys.argv)>3 else 0
    for n in range(lo,hi+1):
        t=time.time()
        fails,st=run(n, extra_m=extra)
        print(n, 'f+1=',f(n)+1,'m<=',n//6+extra, 'fails:',len(fails), fails[:3], st, round(time.time()-t,1), flush=True)
