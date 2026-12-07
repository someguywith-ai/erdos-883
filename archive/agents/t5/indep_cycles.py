import math, random, sys
sys.setrecursionlimit(10000)
def rho(x):
    r=1.0
    for p in range(5,x+1):
        if x%p==0 and all(p%d for d in range(2,int(p**.5)+1)): r*=1-1/p
    return r
def find_cycle(A,L,rng,tries=300):
    A=list(A); adj={a:[b for b in A if b!=a and math.gcd(a,b)==1] for a in A}
    for _ in range(tries):
        s=rng.choice(A); path=[s]; used={s}
        # randomized greedy with backtracking budget
        budget=[4000]
        def dfs(v):
            if len(path)==L: return s in adj[v] 
            budget[0]-=1
            if budget[0]<0: return False
            cand=[w for w in adj[v] if w not in used]
            cand.sort(key=lambda w:(len([x for x in adj[w] if x not in used]),rng.random()))
            for w in cand:
                path.append(w); used.add(w)
                if dfs(w): return True
                path.pop(); used.discard(w)
            return False
        if dfs(s): return list(path)
    return None
def run(n,rng):
    units=[x for x in range(1,n+1) if math.gcd(x,6)==1]; ev=[x for x in range(1,n+1) if x%2==0]; T=[x for x in range(1,n+1) if x%6==3]
    A0=ev+T; f=len(A0); q=n//6; bad=0; tot=0
    units_by_rho=sorted([u for u in units if u>1],key=rho)
    N=len(units)
    for k in sorted({2,3,max(2,N//4),N//2,N-1}):
        if k>N: continue
        for mode in ('lowrho_Uheavyfirst_delete','rand'):
            if mode=='rand': U=rng.sample(units,k)
            else: U=units_by_rho[:k] if k<=len(units_by_rho) else units
            Tl=sorted(T,key=rho,reverse=True); El=sorted(ev,key=rho,reverse=True)
            r=rng.choice([0,min(k-1,len(T)),(k-1)//2]) ; r=min(r,k-1,len(T))
            D=set(Tl[:r])
            rest=k-1-r; D|=set(El[:rest]) if mode!='rand' else set(rng.sample(ev,min(rest,len(ev))))
            if len(D)<k-1: D|=set(rng.sample([x for x in A0 if x not in D],k-1-len(D)))
            A=[x for x in A0 if x not in D]+list(U)
            if len(A)!=f+1: continue
            for m in sorted({1,2,q,max(1,q//2)}):
                tot+=1
                if find_cycle(A,2*m+1,rng) is None: bad+=1; print("NOCYCLE(heuristic)",n,k,mode,m)
    return tot,bad
rng=random.Random(1); T=B=0
for n in list(range(14,60,3))+[60,77,100,121,150,200]:
    t,b=run(n,rng); T+=t; B+=b
print("cases",T,"heuristic-nofind",B)
