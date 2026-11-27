# brute-force check of the pool-count lower bounds used in N0.md Sec.2
import random
from math import gcd
PR=[5,7,11,13,17,19,23,29,31,37,41,43,47]
random.seed(6)
def rho(g):
    r=1.0
    for p in g: r*=1-1/p
    return r
worst={'comb':1e9,'E':1e9,'T':1e9,'ev':1e9}
random.seed(7)
for _ in range(3000):
    n=random.randint(200,60000)
    w=random.randint(1,6); g=random.sample(PR,w); G=1
    for p in g: G*=p
    om=len(g); r=rho(g)
    nonunit=sum(1 for x in range(1,n+1) if (x%2==0 or x%3==0) and gcd(x,G)==1)
    E=sum(1 for x in range(1,n+1) if x%6 in (2,4) and gcd(x,G)==1)
    T=sum(1 for x in range(3,n+1,6) if gcd(x,G)==1)
    ev=sum(1 for x in range(2,n+1,2) if gcd(x,G)==1)
    worst['comb']=min(worst['comb'],nonunit-((2*n/3)*r-(5/6)*2**om))
    worst['E']=min(worst['E'],E-((n/3)*r-(2/3)*2**om))
    worst['T']=min(worst['T'],T-((n/6)*r-0.5*2**om))
    worst['ev']=min(worst['ev'],ev-((n/2)*r-2**om))
print('min (count - bound) over 3000 random (n,g): ',worst,' (all >=0 means bounds hold)')
