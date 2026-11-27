# O5: Window Lemma check over all residues mod 30 (coprimality pattern of x..x+5 depends only on x mod 30)
from math import gcd
from itertools import combinations
bad=0
for x in range(1,31+30):
    W=list(range(x,x+6))
    for rem in W:
        S=[y for y in W if y!=rem]
        if not any(gcd(a,b)==1 and gcd(a,c)==1 and gcd(b,c)==1 for a,b,c in combinations(S,3)): bad+=1
print("window lemma failures over x=1..60, all removals:",bad)
f=lambda n:n//2+n//3-n//6
print("f(n+6)-f(n)==4 for n<=10^5:",all(f(n+6)-f(n)==4 for n in range(1,100001)))
for s in range(3,9):
    ok=all(any(gcd(a,b)==1 and gcd(a,c)==1 and gcd(b,c)==1 for a,b,c in combinations(A,3)) for A in combinations(range(1,s+1),f(s)+1))
    print("base s=%d f=%d:"%(s,f(s)),ok)
