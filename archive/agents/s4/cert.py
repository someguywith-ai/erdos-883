# independent certificate: D = all units (size N) => G([n]\D) bipartite => no odd cycle, hence no C_{2m+1} for any m.
from math import gcd
import sys
for n in range(12,65):
    V=[x for x in range(1,n+1) if x%2==0 or x%3==0]; N=n-len(V)
    # explicit 2-colouring: colour 0 = multiples of 2, colour 1 = odd multiples of 3
    col={x:(0 if x%2==0 else 1) for x in V}
    bad=[(a,b) for i,a in enumerate(V) for b in V[i+1:] if gcd(a,b)==1 and col[a]==col[b]]
    f=n//2+n//3-n//6
    assert not bad and N==n-f==sum(gcd(x,6)==1 for x in range(1,n+1)), n
print("all n=12..64: D=units has size N=n-f, remainder properly 2-coloured (bipartite)")
