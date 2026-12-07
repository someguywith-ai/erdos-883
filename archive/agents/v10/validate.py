"""Cross-validate class-based cycle search against element-level brute force on random sets,
and confirm sharpness: multiples of 2 or 3 (size f(n)) have no odd cycle."""
import random
from cyc import has_cycle_set, find_cycle_set, f
from math import gcd
random.seed(1)
bad=0; tested=0; pos=0
for trial in range(3000):
    n=random.randint(6,24)
    k=random.randint(3,n)
    A=random.sample(range(1,n+1),k)
    for L in (3,5,7,9):
        if L>k: continue
        a=has_cycle_set(A,L); c=find_cycle_set(A,L)
        if c is not None:
            # verify explicit cycle
            assert len(set(c))==L and all(gcd(c[i],c[(i+1)%L])==1 for i in range(L)) and set(c)<=set(A)
        tested+=1; pos+=a
        if a!=(c is not None): bad+=1; print('MISMATCH',n,sorted(A),L,a,c)
print('random cross-validation: tested',tested,'positives',pos,'mismatches',bad)
for n in range(6,200):
    M=[x for x in range(1,n+1) if x%2==0 or x%3==0]
    assert len(M)==f(n)
    # M's coprime graph is bipartite (T={3 mod 6} vs evens not div by 3; multiples of 6 isolated)
    for L in range(3, min(2*(n//6)+1, 15)+1, 2):
        assert not has_cycle_set(M,L), (n,L)
print('sharpness: multiples of 2 or 3 (|M|=f(n)) have no odd cycle of length<=15, n=6..199: OK')
