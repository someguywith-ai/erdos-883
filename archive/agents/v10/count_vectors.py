# Count the number of radical-class count vectors of total f(n)+1 (size of exhaustive search up to twins)
from math import comb
from sympy import primefactors
def rad(x):
    r=1
    for p in primefactors(x): r*=p
    return r
def f(n): return n//2+n//3-n//6
for n in range(6,61,2):
    cls={}
    for x in range(1,n+1): cls.setdefault(rad(x),[]).append(x)
    sizes=[len(v) for v in cls.values()]
    poly=[1]
    for s in sizes:
        new=[0]*(len(poly)+s)
        for i,a in enumerate(poly):
            for j in range(s+1): new[i+j]+=a
        poly=new
    print(n, f(n)+1, len(cls), poly[f(n)+1], comb(n,f(n)+1))
