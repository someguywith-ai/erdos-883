from math import gcd
from fractions import Fraction as F
import random
def pf5(q):
    s=[];d=2;x=q
    while d*d<=x:
        if x%d==0:
            s.append(d)
            while x%d==0: x//=d
        d+=1
    if x>1: s.append(x)
    return [p for p in s if p>=5]
cls={'Ev':(lambda x:x%2==0,F(1,2),lambda w:F(2**w,2)),'T':(lambda x:x%6==3,F(1,6),lambda w:F(2**w,2)),
     'E':(lambda x:x%6 in(2,4),F(1,3),lambda w:F(2,3)*2**w),'U':(lambda x:x%6 in(1,5),F(1,3),lambda w:F(2,3)*2**w)}
worst={k:0 for k in cls}
for trial in range(3000):
    n=random.randint(1,3000)
    ps=random.sample([5,7,11,13,17,19,23,29,31],random.randint(0,4))
    Q=1
    for p in ps: Q*=p
    for k,(P,dens,err) in cls.items():
        Qk=Q*(3 if k in('E','U') and random.random()<.5 else 1)
        c=sum(1 for x in range(1,n+1) if P(x) and gcd(x,Qk)==1)
        rho=F(1)
        for p in pf5(Qk): rho*=(1-F(1,p))
        e=abs(c-dens*n*rho)/err(len(pf5(Qk)))
        worst[k]=max(worst[k],e)
        assert e<=1,(k,n,Qk)
print({k:float(v) for k,v in worst.items()})
