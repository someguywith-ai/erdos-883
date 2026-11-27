"""P3: checks for the triangle theorem (m=1).
(1) Window Lemma: any 5 of 6 consecutive integers contain 3 pairwise coprime ones (all x mod 30, and x<=10^5 directly).
(2) Base cases ex([s]) = f(s) for s=3..8 (brute force over all subsets).
(3) Brute force ex([n]) for n<=24 (all subsets of size f(n)+1) as an independent check; n=1,2 counterexamples.
"""
from math import gcd
from itertools import combinations
def f(n): return n//2+n//3-n//6
def has_tri(S):
    S=list(S)
    for a,b,c in combinations(S,3):
        if gcd(a,b)==1 and gcd(a,c)==1 and gcd(b,c)==1: return True
    return False
bad=0
for x in range(1,100001):
    W=range(x,x+6)
    for drop in W:
        if not has_tri([y for y in W if y!=drop]): bad+=1
print("window lemma failures x<=1e5:",bad)
for s in range(1,9):
    ok=all(has_tri(c) for c in combinations(range(1,s+1),f(s)+1))
    print("s=%d f=%d every (f+1)-subset has triangle: %s"%(s,f(s),ok))
for n in range(3,25):
    ok=all(has_tri(c) for c in combinations(range(1,n+1),f(n)+1))
    print("brute n=%d f=%d : %s"%(n,f(n),ok), flush=True)
