"""Exact (2m+1)-cycle search in coprime graph, using twin classes (same radical => same neighbourhood).
A closed walk on radical classes using class r at most cnt[r] times, consecutive classes coprime,
lifts to a cycle on distinct integers (distinct elements of a class are twins, never adjacent to each other
unless r=1, which has a single element)."""
from math import gcd
import sys
sys.setrecursionlimit(10000)

def rad(x):
    r=1; p=2
    while p*p<=x:
        if x%p==0:
            r*=p
            while x%p==0: x//=p
        p+=1
    if x>1: r*=x
    return r

def f(n): return n//2+n//3-n//6

def has_cycle_classes(rads, cnt, L):
    """rads: list of radicals, cnt: list of counts (>0). Exact search for closed walk of length L."""
    k=len(rads)
    adj=[[j for j in range(k) if j!=i and gcd(rads[i],rads[j])==1] for i in range(k)]
    # order neighbours by degree desc (heuristic)
    deg=[sum(cnt[j] for j in adj[i]) for i in range(k)]
    for i in range(k): adj[i].sort(key=lambda j:-deg[j])
    # bipartite => no odd cycle at all
    col=[-1]*k; bip=True
    for st in range(k):
        if col[st]>=0: continue
        col[st]=0; stack=[st]
        while stack and bip:
            v=stack.pop()
            for w in adj[v]:
                if col[w]<0: col[w]=1-col[v]; stack.append(w)
                elif col[w]==col[v]: bip=False; break
    if bip and L%2==1: return False
    if sum(cnt)<L: return False
    use=[0]*k
    order=sorted(range(k), key=lambda i:-deg[i])
    # canonical: start class s is the minimal (in 'rank') class used
    rank={c:i for i,c in enumerate(order)}
    nodes=[0]
    LIMIT=[2_000_000]
    def dfs(s, v, depth):
        nodes[0]+=1
        if nodes[0]>LIMIT[0]: raise TimeoutError
        if depth==L:
            return s in adj[v] or (False)
        for w in adj[v]:
            if rank[w]<rank[s]: continue
            if use[w]>=cnt[w]: continue
            if depth==L-1 and s not in adj[w]: continue
            use[w]+=1
            if dfs(s,w,depth+1):
                use[w]-=1; return True
            use[w]-=1
        return False
    for s in order:
        use[s]=1
        r=dfs(s,s,1)
        use[s]=0
        if r: return True
    return False

def has_cycle_set(A, L):
    cl={}
    for x in A: cl[rad(x)]=cl.get(rad(x),0)+1
    rads=list(cl); cnt=[cl[r] for r in rads]
    return has_cycle_classes(rads,cnt,L)

def find_cycle_set(A,L):
    """Return an explicit cycle (list of ints) or None; brute force on elements (for spot checks)."""
    A=sorted(A); idx={a:i for i,a in enumerate(A)}
    adj={a:[b for b in A if b!=a and gcd(a,b)==1] for a in A}
    path=[]; used=set()
    def dfs(s,v):
        if len(path)==L: return s in adj[v]
        for w in adj[v]:
            if w<s or w in used: continue
            used.add(w); path.append(w)
            if dfs(s,w): return True
            used.discard(w); path.pop()
        return False
    for s in A:
        used={s}; path=[s]
        if dfs(s,s): return list(path)
    return None
