import random, math, sys
from math import gcd
sys.path.insert(0,'.')
import sim_cycles as sc
sc.build_tables(6000)
def omega(x):
    c=0
    while x>1:
        p=sc.SPF[x]; c+=1
        while x%p==0: x//=p
    return c
def rad_rho(x): return sc.rho(x)
rng=random.Random(5); worst={'T':1e9,'E':1e9,'S':1e9,'EuS':1e9}; viol=0; rho_viol=0; tot=0
for n in (300,301,302,303,304,305,997,1500,2999,4000,5999):
    U=[x for x in range(1,n+1) if x%2 and x%3]
    T=list(range(3,n+1,6)); E=[x for x in range(2,n+1) if x%2==0 and x%3]; S=list(range(6,n+1,6))
    assert len(T)==(n+3)//6
    for _ in range(1500):
        a=rng.choice(U); b=rng.choice(U); d=a*b
        # primes of ab
        # a,b<=n<=6000 but a*b can exceed table: factor separately
        ps=set()
        for y in (a,b):
            while y>1:
                p=sc.SPF[y]; ps.add(p)
                while y%p==0: y//=p
        r_ab=1.0
        for p in ps: r_ab*=1-1/p
        if r_ab < sc.rho(a)*sc.rho(b)-1e-12: rho_viol+=1
        w=len(ps); err=2**w
        cT=sum(1 for t in T if gcd(t,a)==1 and gcd(t,b)==1)
        cE=sum(1 for t in E if gcd(t,a)==1 and gcd(t,b)==1)
        cS=sum(1 for t in S if gcd(t,a)==1 and gcd(t,b)==1)
        # model: T mass q (NOT 2q): |T| rho ; E mass 2q ; S mass q ; evens 3q   (q=n/6, pools exact: |T|,|E|,|S|)
        for nm,c,sz in (('T',cT,len(T)),('E',cE,len(E)),('S',cS,len(S)),('EuS',cE+cS,len(E)+len(S))):
            slack=c-(sz*r_ab-err); worst[nm]=min(worst[nm],slack)
            if slack<0: viol+=1
        # the stated claim with q = n/6 in place of |T|:
        tot+=1
print("pairs",tot,"rho(ab)<rho(a)rho(b) violations",rho_viol,"count-bound violations",viol)
print("min slack (actual - (|pool|*rho(ab) - 2^omega(ab)))",worst)
# claim 2q for T would be false:
n=3000; U=[x for x in range(1,n+1) if x%2 and x%3]; T=list(range(3,n+1,6))
a=U[0]; print("sanity: n=3000,a=1: coprime T =",len([t for t in T if gcd(t,1)==1]),"|T|=",len(T),"q=",n/6)
