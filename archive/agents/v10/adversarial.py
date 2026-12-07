"""Adversarial check for larger n. Extremal structure: M = multiples of 2 or 3 (|M| = f(n), bipartite
coprime graph). Near-extremal sets A = (M \\ R) u W with W a set of units (coprime to 6),
|W| = |R| + 1. Up to twins only the radical classes matter. We enumerate all R with up to RMAX
removed elements (by class) and all W (by unit class) of size |R|+1, and check every 1 <= m <= n/6.
Plus a random local search (swap moves) over sets of size f(n)+1 biased toward M."""
import sys, itertools, random, time
from cyc import rad, f
from cyc import has_cycle_classes
def classes(xs):
    d={}
    for x in xs: d[rad(x)]=d.get(rad(x),0)+1
    return d
def check(cl, n):
    rr=list(cl); cc=[cl[r] for r in rr]
    bad=[]
    for m in range(1,n//6+1):
        try:
            if not has_cycle_classes(rr,cc,2*m+1): bad.append(m)
        except TimeoutError:
            bad.append(('timeout',m))
    return bad
def structured(n, RMAX):
    M=[x for x in range(1,n+1) if x%2==0 or x%3==0]
    U=[x for x in range(1,n+1) if x%2 and x%3]
    Mc=classes(M); Uc=classes(U)
    Mr=sorted(Mc); Ur=sorted(Uc)
    tested=0; fails=[]
    for r in range(0,RMAX+1):
        # multiset of removals from M classes
        for rem in itertools.combinations_with_replacement(Mr, r):
            remc={}
            for x in rem: remc[x]=remc.get(x,0)+1
            if any(remc[x]>Mc[x] for x in remc): continue
            for add in itertools.combinations_with_replacement(Ur, r+1):
                addc={}
                for x in add: addc[x]=addc.get(x,0)+1
                if any(addc[x]>Uc[x] for x in addc): continue
                cl=dict(Mc)
                for x,c in remc.items():
                    cl[x]-=c
                    if cl[x]==0: del cl[x]
                for x,c in addc.items(): cl[x]=cl.get(x,0)+c
                assert sum(cl.values())==f(n)+1
                tested+=1
                b=check(cl,n)
                if b: fails.append((rem,add,b))
    return tested, fails
def local_search(n, iters, seed):
    rng=random.Random(seed)
    M=[x for x in range(1,n+1) if x%2==0 or x%3==0]
    allx=list(range(1,n+1))
    fails=[]; tested=0
    for it in range(iters):
        # random near-extremal set: drop d random elements of M, add d+1 random others
        d=rng.randint(0,n//4)
        keep=rng.sample(M, len(M)-d)
        rest=[x for x in allx if x not in keep]
        A=keep+rng.sample(rest, d+1)
        tested+=1
        b=check(classes(A),n)
        if b: fails.append((sorted(A),b))
    return tested, fails
if __name__=='__main__':
    lo,hi,RMAX,iters=map(int,sys.argv[1:5])
    for n in range(lo,hi+1):
        t=time.time()
        T,F=structured(n,RMAX)
        T2,F2=local_search(n,iters,n)
        print(n,'structured',T,'fails',len(F),F[:2],'| random',T2,'fails',len(F2),F2[:1],round(time.time()-t,1),flush=True)
