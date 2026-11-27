import pipeline as P, math, random, sympy
for x in random.sample(range(1,P.NMAX),2000)+[85085,5*7*11*13*17*2,1,3,5]:
    ps=sorted(p for p in sympy.factorint(x) if p>=5)
    assert sorted(int(v) for v in P.PS[x] if v>0)==ps,(x,ps,P.PS[x])
    assert abs(P.RHO[x]-math.prod(1-1/p for p in ps))<1e-12
for n in [100,1000,5000,20011,355620]:
    for _ in range(30):
        a=random.randrange(1,n+1); b=random.randrange(1,n+1)
        ps=set(int(v) for v in list(P.PS[a])+list(P.PS[b]) if v>0)
        g=lambda cond: sum(1 for e in range(1,n+1) if cond(e) and all(e%p for p in ps)) if n<30000 else None
        if n<30000:
            assert P.gamma1(a,b,n,'ev')==g(lambda e:e%2==0)
            assert P.gamma1(a,b,n,'E')==g(lambda e:e%6 in (2,4))
            assert P.gamma1(a,b,n,'T')==g(lambda e:e%6==3)
print("ok")
for n,exp in [(10**3,4),(10**5,245),(10**7,18120)]:
    print(n,P.U2(n),P.U2(n)//4,exp)
