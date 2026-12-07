import itertools, math, random, sys
import numpy as np
def f(n): return n//2+n//3-n//6
random.seed(1)
def find_cycle(avail, k, tries=30):
    """random DFS for a k-cycle within avail (list). returns list of cycles found"""
    avail=list(avail); out=[]
    adj={a:[b for b in avail if b!=a and math.gcd(a,b)==1] for a in avail}
    def dfs(path, used):
        if len(path)==k:
            if math.gcd(path[-1],path[0])==1: return list(path)
            return None
        nb=adj[path[-1]][:]; random.shuffle(nb)
        for b in nb:
            if b in used: continue
            path.append(b); used.add(b)
            r=dfs(path,used)
            if r: return r
            path.pop(); used.discard(b)
        return None
    for t in range(tries):
        s=random.choice(avail)
        r=dfs([s],{s})
        if r: out.append(r)
    return out
def cover(n,k):
    d=n-f(n)-1
    V=list(range(1,n+1))
    Ds=np.array([sum(1<<x for x in D) for D in itertools.combinations(V,d)],dtype=np.int64)
    unc=np.ones(len(Ds),bool); chosen=[]
    while unc.any():
        i=int(np.argmax(unc))
        Dset={x for x in V if (int(Ds[i])>>x)&1}
        cands=find_cycle([x for x in V if x not in Dset],k)
        if not cands: print("FAIL",n,k,Dset); return None
        best=None;bc=-1
        for c in cands:
            m=sum(1<<x for x in c)
            cnt=int(np.count_nonzero(unc & ((Ds & m)==0)))
            if cnt>bc: bc=cnt;best=(c,m)
        chosen.append(best[0]); unc &= ~((Ds & best[1])==0)
    return d,len(Ds),chosen
res={}
for n in range(18,24):
    for k in (5,7):
        r=cover(n,k); print(n,k,r[0],r[1],len(r[2]),file=sys.stderr); res[(n,k)]=r[2]
import json
json.dump({f"{n}_{k}":v for (n,k),v in res.items()},open(sys.argv[1],'w'))
