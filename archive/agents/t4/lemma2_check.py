"""Brute-force check of the Lemma 2 length identity on random cycles of coprime graphs G(A).
Classes: E=2,4 mod 6; T=3 mod 6; S=0 mod 6; U=1,5 mod 6.  Cycle = simple cycle in coprime graph.
Candidates: (F1) |C|=2t+j-eTU+eUU  (STATE.md)   (F2) |C|=2t+2j-eTU-eUU  (DAG in transcript)."""
import random, math
def cls(x):
    r=x%6
    return 'E' if r in(2,4) else 'T' if r==3 else 'S' if r==0 else 'U'
def rand_cycle(A,adj,L,tries=15):
    for _ in range(tries):
        s=random.choice(A); path=[s]; used={s}
        def dfs():
            if len(path)==L: return s in adj[path[-1]]
            nb=[v for v in adj[path[-1]] if v not in used]; random.shuffle(nb)
            for v in nb[:4]:
                path.append(v); used.add(v)
                if dfs(): return True
                path.pop(); used.discard(v)
            return False
        if dfs(): return list(path)
    return None
random.seed(1); bad1=bad2=tot=0
for _ in range(300):
    n=random.randint(30,120); A=random.sample(range(1,n+1),random.randint(10,n//2+10))
    adj={a:{b for b in A if b!=a and math.gcd(a,b)==1} for a in A}
    L=random.randint(3,11); C=rand_cycle(A,adj,L)
    if not C: continue
    tot+=1
    cl=[cls(x) for x in C]; t=cl.count('T'); j=cl.count('U'); eTU=eUU=0
    for i in range(L):
        a,b=cl[i],cl[(i+1)%L]; s={a,b}
        if s=={'T','U'}: eTU+=1
        if a==b=='U': eUU+=1
        assert math.gcd(C[i],C[(i+1)%L])==1
    assert len(set(C))==L
    bad1+= L!=2*t+j-eTU+eUU; bad2+= L!=2*t+2*j-eTU-eUU
print("cycles",tot,"F1 (STATE.md) violations",bad1,"F2 violations",bad2)
