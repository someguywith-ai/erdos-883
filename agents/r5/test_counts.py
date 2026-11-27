import random, math
from math import gcd
from sympy import primerange, factorint
random.seed(2)
PR=list(primerange(5,200))
worst_ev=1e9; worst_E=1e9
for t in range(4000):
    n=random.randint(50,20000)
    w=random.randint(1,5)
    ps=random.sample(PR[:25] if random.random()<.7 else PR, w)
    x=1
    for p in ps: x*=p
    rho=1.0
    for p in ps: rho*=1-1/p
    ev=sum(1 for e in range(2,n+1,2) if gcd(e,x)==1)
    E =sum(1 for e in range(2,n+1) if e%6 in (2,4) and gcd(e,x)==1)
    lb_ev=n/2*rho-2**w
    lb_E = n/3*rho-(2/3)*2**w
    worst_ev=min(worst_ev,ev-lb_ev); worst_E=min(worst_E,E-lb_E)
    assert ev>=lb_ev and E>=lb_E,(n,ps,ev,lb_ev,E,lb_E)
    # also check rho(rad(ab))>=rho(a)rho(b)
print("coprime-count bounds hold; min slack evens",worst_ev,"E",worst_E)
# rho(ab)>=rho(a)rho(b)
def rho(x): 
    r=1.0
    for p in factorint(x):
        if p>=5: r*=1-1/p
    return r
for t in range(20000):
    a=random.randint(1,10**6); b=random.randint(1,10**6)
    assert rho(a*b)>=rho(a)*rho(b)-1e-15
print("rho(ab)>=rho(a)rho(b) ok")
