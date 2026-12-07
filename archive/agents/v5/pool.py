import math, random, itertools
rng=random.Random(5)
P=[p for p in range(5,400) if all(p%d for d in range(2,int(p**.5)+1))]
worst={}
cnt=0
for trial in range(20000):
    n=rng.randint(1,3000)
    w=rng.randint(0,5)
    g=1
    for p in rng.sample(P[:30],w): g*=p
    rho=1.0
    for p in P:
        if g%p==0: rho*=1-1/p
    ws=sum(1 for p in P if g%p==0)
    ev=sum(1 for x in range(2,n+1,2) if math.gcd(x,g)==1)
    E=sum(1 for x in range(1,n+1) if x%6 in (2,4) and math.gcd(x,g)==1)
    T=sum(1 for x in range(3,n+1,6) if math.gcd(x,g)==1)
    U=sum(1 for x in range(1,n+1) if x%2 and x%3 and math.gcd(x,g)==1)
    for name,c,lb in (('ev',ev,n/2*rho-2**(ws-1) if ws else n/2*rho-1),('E',E,n/3*rho-2/3*2**ws),('T',T,n/6*rho-0.5*2**ws),('U',U,n/3*rho-2/3*2**ws)):
        s=c-lb
        if name not in worst or s<worst[name][0]: worst[name]=(s,n,g)
    cnt+=1
print(cnt,worst)
