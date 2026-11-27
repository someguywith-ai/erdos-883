import random, sys, numpy as np
from test_dom import *
rnd=random.Random(5); viol=0; tests=0
# (A) hill-climb adversary (swap units / T-deletions) minimising max-over-strategy slack; must never beat the rho-ordered model
for n in (600,1500):
    c=Ctx(n); allU=[c.rho[x] for x in c.units]; allT=[c.rho[x] for x in c.T]; N=len(allU); nT=len(allT)
    for (kf,rf,mf) in ((0.3,0.0,1.0),(0.6,0.0,0.95),(0.9,0.5,1.0),(1.0,0.9,1.0),(0.5,0.5,0.7),(0.8,0.2,0.5)):
        k=max(2,int(kf*N)); r=min(k-1,int(rf*k),nT); m=max(1,int(mf*c.q)); D=k-1-r; DE=min(D,c.nE); DS=D-DE
        mu,mt=model_sets(c,k,r); B=best_slack(c,mu,mt,m,r,DE,DS,js=None)
        # state: indices
        Uidx=set(rnd.sample(range(N),k)); Tdel=set(rnd.sample(range(nT),r))
        def val(Uidx,Tdel):
            Uv=[allU[i] for i in Uidx]; TAv=[allT[i] for i in range(nT) if i not in Tdel]
            return best_slack(c,Uv,TAv,m,r,DE,DS)
        cur=val(Uidx,Tdel)
        for it in range(150):
            U2=set(Uidx); T2=set(Tdel)
            if rnd.random()<.6 and k<N:
                a=rnd.choice(list(U2)); b=rnd.randrange(N)
                if b in U2: continue
                U2.remove(a); U2.add(b)
            elif r>0:
                a=rnd.choice(list(T2)); b=rnd.randrange(nT)
                if b in T2: continue
                T2.remove(a); T2.add(b)
            v=val(U2,T2)
            if v<=cur: Uidx,Tdel,cur=U2,T2,v
        tests+=1
        print(f"n={n} k={k} r={r} m={m}: model {B:.2f}  hill-climb min {cur:.2f}", "VIOL" if cur<B-1e-7 else "")
        viol+= cur<B-1e-7
# (B) forced defect endpoints: u* arbitrary unit, tau* arbitrary T. strategy: u* at chain end, tau* at block end.
# Shift lemma: Hall(c) holds for actual if model has Hall(c+s) (s=#extras) and extras >= s+c
for n in (600,1500,3000):
    c=Ctx(n); allU=[c.rho[x] for x in c.units]; allT=[c.rho[x] for x in c.T]; N=len(allU); nT=len(allT)
    for trial in range(60):
        k=rnd.randint(3,N); r=rnd.randint(0,min(k-1,nT-2)); D=k-1-r; DE=min(D,c.nE); DS=D-DE
        m=rnd.randint(2,c.q)
        mu,mt=model_sets(c,k,r)
        Uidx=rnd.sample(range(N),k); Tdel=set(rnd.sample(range(nT),r))
        Uv=[allU[i] for i in Uidx]; TA=[i for i in range(nT) if i not in Tdel]
        us=rnd.choice(Uv); ts=allT[rnd.choice(TA)]
        for j in rnd.sample(range(2,min(k,m)+1),min(4,min(k,m)-1)) if min(k,m)>=3 else []:
            t=m+1-j
            if t<2 or t>len(TA): continue
            Uo=list(Uv); Uo.remove(us); To=[allT[i] for i in TA]; To.remove(ts)
            # model list (free choice) and its Hall slack
            Xm=lists(c,mu,mt,j,t,r,DE,DS); sm_=slack(Xm)
            # actual with forced endpoints: top-(j-1) of U\u*, then u* appended at end; same for T
            bU=sorted(Uo)[len(Uo)-(j-1):]; bT=sorted(To)[len(To)-(t-1):]
            pu=prods(bU) if j-1>=2 else []; pt=prods(bT) if t-1>=2 else []
            ex_link=c.Pev*(us*interleave(bU)[-1]); ex_T=c.nE*(ts*interleave(bT)[-1])
            LU=list(np.maximum(0,c.Pev*np.array(pu)-DE-DS)+np.maximum(0,c.PT*np.array(pu)-r-t)) if pu else []
            LT=list(c.nE*np.array(pt)-DE) if pt else []
            ex1=max(0,ex_link-DE-DS)+max(0,c.PT*us*interleave(bU)[-1]-r-t); ex2=ex_T-DE
            Y=LU+LT+[ex1,ex2]; s=2
            tests+=1
            pred=min(sm_-s, min(ex1,ex2)-s)
            if slack(Y)<pred-1e-7: viol+=1; print("VIOL shift",n,k,r,m,j,t,slack(Y),pred)
print("tests",tests,"viol",viol)
