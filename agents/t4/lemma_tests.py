"""Random tests: (a) Shift Lemma, (b) Lemma G greedy SDR, (c) interleave-removal domination (as stated in transcript:
removing the s lowest-rho (heaviest) elements of a heavy/light interleaved list: sorted pair products dominate pointwise)."""
import random
import numpy as np
random.seed(5)
# (a) Shift lemma: x sorted, x_i>=i+s (1-indexed), insert s values each >=s => y_i>=i for all i
bad=0
for _ in range(20000):
    N=random.randint(1,12); s=random.randint(0,5)
    x=sorted(random.randint(i+1+s, i+1+s+random.randint(0,4)) for i in range(N))
    x=sorted(max(v,i+1+s) for i,v in enumerate(x))
    ins=[random.randint(s,s+10) for _ in range(s)]
    y=sorted(x+ins)
    if any(v<i+1 for i,v in enumerate(y)): bad+=1
print("shift lemma violations",bad)
# (b) Lemma G: sets with |X_(i)|>=i sorted -> SDR exists via greedy
bad=0
for _ in range(20000):
    N=random.randint(1,9); U=list(range(30))
    sizes=sorted(random.randint(i+1,i+4) for i in range(N)); sizes=[max(sz,i+1) for i,sz in enumerate(sizes)]
    sets=[set(random.sample(U,min(30,sz))) for sz in sizes]
    used=set(); ok=True
    for S in sets:
        c=S-used
        if not c: ok=False;break
        used.add(min(c))
    bad+= (not ok)
print("lemma G violations",bad)
# (c) domination by removing heaviest
def pairs(rhos):
    x=sorted(rhos); n=len(x); seq=[0]*n
    seq[0::2]=x[::-1][:(n+1)//2]; seq[1::2]=x[:n//2]
    return np.array([seq[i]*seq[i+1] for i in range(n-1)])
bad=0; tests=0
for _ in range(20000):
    n=random.randint(3,14); r=[random.uniform(0.1,1) for _ in range(n)]
    s=random.randint(1,n-2)
    a=np.sort(pairs(r)); b=np.sort(pairs(sorted(r)[s:]))   # remove s smallest rho
    # new list has fewer pairs: compare i-th smallest of new vs i-th smallest of old
    tests+=1
    if any(b[i]<a[i]-1e-12 for i in range(len(b))): bad+=1
print("domination (remove s smallest-rho) violations",bad,"of",tests)
