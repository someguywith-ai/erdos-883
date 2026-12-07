#!/usr/bin/env python3
"""R1: randomised exact-rho tests of the Domination Lemma for the rho-only LB.
LB_link(a,b)=(Pev*rho(a)rho(b)-DE-DS)^+ + (PT*rho(a)rho(b)-r-t)^+   (bridge links; evens OR unused surviving T)
LB_T(a,b)  = PE*rho(a)rho(b)-DE                                      (T-block connectors, from E)
Strategy(A,j,t): bridges = top-j rho of U ; T-block = top-t rho of T_A ; interleave (top,bottom,2nd top,2nd bottom,...)
slack(list)=min_i (sorted_i - i)   (Lemma G: >=0 needed; i 1-indexed)."""
import random, sys, numpy as np
def rho_table(n):
    rho=np.ones(n+1); 
    sieve=np.ones(n+1,bool)
    for p in range(2,n+1):
        if sieve[p]:
            sieve[2*p::p]=False
            if p>=5: rho[p::p]*=(1-1/p)
    return rho
def interleave(x):            # x ascending values
    x=sorted(x); N=len(x); seq=[0]*N; seq[0::2]=x[::-1][:(N+1)//2]; seq[1::2]=x[:N//2]; return seq
def prods(x):
    s=interleave(x); return [s[i]*s[i+1] for i in range(len(s)-1)]
def slack(L):
    L=np.sort(np.array(L)); return float((L-np.arange(1,len(L)+1)).min()) if len(L) else 1e9
class Ctx:
    def __init__(s,n):
        s.n=n; s.rho=rho_table(n); s.q=n//6
        s.units=[x for x in range(1,n+1) if x%2 and x%3]
        s.T=[x for x in range(3,n+1,6)]
        s.nE=sum(1 for x in range(1,n+1) if x%6 in(2,4)); s.Pev=n//2; s.PT=len(s.T)
def lists(c,Uv,TAv,j,t,r,DE,DS):
    """Uv, TAv: rho-values (any order) of U and T_A. returns demand list for strategy (j,t)"""
    Uv=sorted(Uv); TAv=sorted(TAv)
    L=[]
    if j>=2:
        p=np.array(prods(Uv[len(Uv)-j:]))
        L+=list(np.maximum(0,c.Pev*p-DE-DS)+np.maximum(0,c.PT*p-r-t))
    if t>=2:
        p=np.array(prods(TAv[len(TAv)-t:])); L+=list(c.nE*p-DE)
    return L
def best_slack(c,Uv,TAv,m,r,DE,DS,js=None):
    k=len(Uv); best=-1e18
    for j in (js or range(0,min(k,m+1)+1)):
        t=m+1-j
        if t<0 or t>len(TAv): continue
        best=max(best,slack(lists(c,Uv,TAv,j,t,r,DE,DS)))
    return best
def model_sets(c,k,r):
    ru=sorted(c.rho[x] for x in c.units)[:k]
    rt=sorted(c.rho[x] for x in c.T); rt=rt[:len(rt)-r]
    return ru,rt
if __name__=="__main__":
    rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    viol=0; tests=0
    for n in (600,1200,2500,6000):
        c=Ctx(n); allU=[c.rho[x] for x in c.units]; allT=[c.rho[x] for x in c.T]
        N=len(allU); nT=len(allT)
        for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 60):
            k=rnd.randint(2,N); r=rnd.randint(0,min(k-1,nT)); D=k-1-r
            m=rnd.randint(1,c.q)
            # adversary: random-ish U (mix of random / biased low), random T deletions
            if trial%3==0: Uv=rnd.sample(allU,k)
            elif trial%3==1:
                order=sorted(range(N),key=lambda i:allU[i]); S=set(order[:k]); out=[i for i in order[k:]]
                for _ in range(rnd.randint(1,max(1,k//5))):
                    if not out: break
                    a=rnd.choice(sorted(S)); b=out.pop(rnd.randrange(len(out))); S.remove(a); S.add(b)  # distinct vertices
                Uv=[allU[i] for i in S]
            else:
                w=np.array(allU)**-6; w/=w.sum(); Uv=list(np.array(allU)[np.random.default_rng(trial).choice(N,k,replace=False,p=w)])
            TAv=rnd.sample(allT,nT-r)
            DE=rnd.randint(0,min(D,c.nE)); DE_worst=min(D,c.nE); DS=D-DE; DS_w=D-DE_worst
            mu,mt=model_sets(c,k,r)
            for j in rnd.sample(range(0,min(k,m+1)+1),min(6,min(k,m+1)+1)):
                t=m+1-j
                if t<0 or t>len(TAv): continue
                tests+=1
                a=slack(lists(c,Uv,TAv,j,t,r,DE,DS)); b=slack(lists(c,mu,mt,j,t,r,DE_worst,DS_w))
                if a<b-1e-7: viol+=1; print("VIOL (i)/(ii)/DE",n,k,r,m,j,a,b)
                # removal monotonicity (iii): fewer bridges / smaller block, same pools bound (t' <= t)
                for (j2,t2) in ((j-1,t),(j,t-1),(j-2,t-1)):
                    if j2<0 or t2<0: continue
                    tests+=1
                    a2=slack(lists(c,mu,mt,j2,t2,r,DE_worst,DS_w)); 
                    # compare with model(j,t) but link pool uses -t (the larger t): model list for (j2,t2) with t kept as t
                    L2=lists(c,mu,mt,j2,t,r,DE_worst,DS_w) if j2>=0 else []
                    L2b=[]  # build explicitly: bridges j2, block t2, but pool penalty t (box pessimism)
                    Uv_s=sorted(mu); Tv_s=sorted(mt)
                    if j2>=2:
                        p=np.array(prods(Uv_s[len(Uv_s)-j2:])); L2b+=list(np.maximum(0,c.Pev*p-DE_worst-DS_w)+np.maximum(0,c.PT*p-r-t))
                    if t2>=2:
                        p=np.array(prods(Tv_s[len(Tv_s)-t2:])); L2b+=list(c.nE*p-DE_worst)
                    if slack(L2b)<b-1e-7: viol+=1; print("VIOL (iii)",n,k,r,m,j,t,j2,t2,slack(L2b),b)
            # max over strategies: actual >= model
            tests+=1
            A=best_slack(c,Uv,TAv,m,r,DE,DS); B=best_slack(c,mu,mt,m,r,DE_worst,DS_w)
            if A<B-1e-7: viol+=1; print("VIOL maxstrat",n,k,r,m,A,B)
            # direction checks (should be strictly "better" for strategy)
            Tlow=sorted(allT)[r:]   # delete LOWEST-rho T instead
            tests+=1
            if best_slack(c,mu,Tlow,m,r,DE_worst,DS_w)<B-1e-7: viol+=1; print("VIOL: lowest-rho T deletion worse?!")
            Uhi=sorted(allU)[N-k:]
            tests+=1
            if best_slack(c,Uhi,mt,m,r,DE_worst,DS_w)<B-1e-7: viol+=1; print("VIOL: highest U worse?!")
    print("tests",tests,"violations",viol)
