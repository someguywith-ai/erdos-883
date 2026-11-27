import random, numpy as np
from test_dom import *
rnd=random.Random(7)
# replay generation exactly as in main until the violation (n=600 only, find failing j)
for n in (600,):
    c=Ctx(n); allU=[c.rho[x] for x in c.units]; allT=[c.rho[x] for x in c.T]; N=len(allU); nT=len(allT)
    for trial in range(60):
        k=rnd.randint(2,N); r=rnd.randint(0,min(k-1,nT)); D=k-1-r; m=rnd.randint(1,c.q)
        if trial%3==0: Uv=rnd.sample(allU,k)
        elif trial%3==1:
            srt=sorted(allU); Uv=srt[:k]
            for _ in range(rnd.randint(1,max(1,k//5))):
                a=rnd.randrange(k); Uv[a]=rnd.choice(allU)
        else:
            w=np.array(allU)**-6; w/=w.sum(); Uv=list(np.array(allU)[np.random.default_rng(trial).choice(N,k,replace=False,p=w)])
        TAv=rnd.sample(allT,nT-r)
        DE=rnd.randint(0,min(D,c.nE)); DEw=min(D,c.nE); DS=D-DE; DSw=D-DEw
        mu,mt=model_sets(c,k,r)
        rnd.sample(range(0,min(k,m+1)+1),min(6,min(k,m+1)+1))
        if (k,r,m)==(143,69,42):
            print("trial",trial,"mod3",trial%3)
            for j in range(0,min(k,m+1)+1):
                t=m+1-j
                if t<0 or t>len(TAv): continue
                a=slack(lists(c,Uv,TAv,j,t,r,DE,DS)); b=slack(lists(c,mu,mt,j,t,r,DEw,DSw))
                if a<b-1e-7: print("j",j,"t",t,a,b)
            break
