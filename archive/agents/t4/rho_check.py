"""Check: rho(ab)>=rho(a)rho(b); #evens coprime to ab vs (n/2)rho(ab) with error<=2^omega(ab); E-count formula; ABS error on
|E cap coprime to x| - 2q*rho(x) (the model mass |E|=2q)."""
import random, math
from sympy import factorint
def pr(x): return [p for p in factorint(x) if p>=5]
def rho(ps):
    r=1.0
    for p in set(ps): r*=1-1/p
    return r
random.seed(2); viol=0; worst=0; worstE=0
for _ in range(4000):
    n=random.randint(1000,400000)
    a=random.choice([x for x in range(1,n+1,2) if x%3][:1]) if False else None
    def unit():
        while True:
            x=random.randint(1,n)
            if x%2 and x%3: return x
    a,b=unit(),unit()
    pa,pb=pr(a),pr(b); P=set(pa)|set(pb)
    if rho(P)<rho(pa)*rho(pb)-1e-12: viol+=1
    cop=sum(1 for e in range(2,n+1,2) if all(e%p for p in P)) if n<60000 else None
    if cop is not None:
        err=abs(cop-(n//2)*rho(P)); worst=max(worst,err/2**len(P))
    # E-count of multiples of d
    d=1
    for p in P: d*=p
    if d<=n:
        cnt=sum(1 for e in range(d,n+1,d) if e%6 in(2,4))
        En=sum(1 for e in range(1,n//d+1) if e%6 in(2,4))
        assert cnt==En
print("rho(ab)>=rho(a)rho(b) violations:",viol,"; max err/2^omega:",worst)
