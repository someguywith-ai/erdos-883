"""Adversarial near-extremal families for larger n, checked with the exact C checker ./chk.
Family S1: (M \\ R) u W, M = multiples of 2 or 3, |R| <= 1 exhaustive (by twin class), |W| = |R|+1 units.
Family S2: |R| = 2 (random sample), |W| = 3.
Family E : all evens + T' (odd mult. of 3) + W (units), |T'|+|W| = |T|+1 - d where d evens are dropped
           (d in 0..2), random with W biased small (1..4 units) and toward units sharing primes with T.
Every instance has |A| = f(n)+1 and is checked for every 1 <= m <= n/6."""
import sys, random, itertools, subprocess, time
from cyc import rad, f
def mkline(n, A):
    d={}
    for x in A: d[rad(x)]=d.get(rad(x),0)+1
    return f"{n} {len(d)} "+" ".join(f"{r} {c}" for r,c in d.items())
def gen(n, rng, nS2, nE):
    M=[x for x in range(1,n+1) if x%2==0 or x%3==0]
    U=[x for x in range(1,n+1) if x%2 and x%3]
    E=[x for x in range(1,n+1) if x%2==0]
    T=[x for x in range(1,n+1) if x%6==3]
    # twin-class representatives
    def reps(xs):
        seen={}; 
        for x in xs: seen.setdefault(rad(x),x)
        return list(seen.values())
    Mr, Ur = reps(M), U  # W drawn from units directly (classes may have >1 member)
    out=[]
    for w in Ur: out.append(('S1r0',M+[w]))
    for r in Mr:
        Mm=[x for x in M if x!=r]
        for w1,w2 in itertools.combinations(U,2):
            out.append(('S1r1',Mm+[w1,w2]))
    for _ in range(nS2):
        R=rng.sample(M,2); W=rng.sample(U,3)
        out.append(('S2',[x for x in M if x not in R]+W))
    Tsh=[u for u in U if u>1 and any(rad(u)%p==0 for p in (5,7,11,13))]
    for _ in range(nE):
        d=rng.choice([0,0,1,2]); Ed=rng.sample(E,len(E)-d)
        budget=len(T)+1+d
        wsize=min(budget, rng.choice([1,1,2,2,3,4,rng.randint(1,budget)]))
        pool=Tsh if (Tsh and rng.random()<0.6 and len(Tsh)>=wsize) else U
        W=rng.sample(pool,min(wsize,len(pool)))
        Tp=rng.sample(T,min(len(T),budget-len(W)))
        A=Ed+Tp+W
        if len(A)!=f(n)+1: continue
        out.append(('E',A))
    return out
if __name__=='__main__':
    lo,hi,nS2,nE=map(int,sys.argv[1:5])
    p=subprocess.Popen(['nice','-n','19','./chk'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    for n in range(lo,hi+1):
        t=time.time(); rng=random.Random(n)
        inst=gen(n,rng,nS2,nE); fails=[]; cnt={}
        for tag,A in inst:
            assert len(set(A))==len(A)==f(n)+1 and all(1<=x<=n for x in A)
            p.stdin.write(mkline(n,A)+"\n"); res=p.stdout.readline().split()[1:]
            cnt[tag]=cnt.get(tag,0)+1
            if res: fails.append((tag,sorted(A),res))
        print(n,'f+1=',f(n)+1,'m<=',n//6,'instances',cnt,'FAILS',len(fails),fails[:2],round(time.time()-t,1),flush=True)
