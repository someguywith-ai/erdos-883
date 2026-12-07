#!/usr/bin/env python3
"""S1: build ACTUAL cycles for 1<=k<0.05q with the strategy of SMALLK.md (j=max(1,m+1-|T_A|) bridges, tau_def coprime to u*,
block = tau_def + heaviest t-1 of T_A\\{tau_def} interleaved, E/S demands via exact-degree greedy SDR (Lemma G order)); independent verification.
usage: sim_small.py nmin nmax count seed [bridgemode=light|heavy|rand]"""
import sys, random, math
from math import gcd
import numpy as np
nmin,nmax,cnt,seed=map(int,sys.argv[1:5]); BM=sys.argv[5] if len(sys.argv)>5 else 'light'
rng=random.Random(seed)
N=nmax+10
spf=list(range(N+1))
for i in range(2,int(N**.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
def primes5(x):
    ps=[]
    while x>1:
        p=spf[x]
        while x%p==0: x//=p
        if p>=5: ps.append(p)
    return ps
def rho(x):
    r=1.0
    for p in primes5(x): r*=1-1/p
    return r
RHO=[1.0]*(N+1)
for x in range(2,N+1): RHO[x]=rho(x)
def run(n,k,rmode,dEfrac,m_choice,stats):
    U=[x for x in range(1,n+1) if x%2 and x%3]; T=list(range(3,n+1,6))
    E=[x for x in range(2,n+1) if x%2==0 and x%3]; S=list(range(6,n+1,6)); q=n/6
    Uk=sorted(U,key=lambda u:(RHO[u],u))[:k]            # adversary: k lowest-rho units
    Dtot=k-1
    r=min(Dtot,len(T)) if rmode=='max' else (0 if rmode=='zero' else rng.randint(0,Dtot))
    rest=Dtot-r; dE=int(rest*dEfrac); dS=rest-dE
    Tdel=set(sorted(T,key=lambda x:(-RHO[x],x))[:r])    # delete heaviest T
    Edel=set(sorted(E,key=lambda x:(-RHO[x],x))[:dE])   # delete heaviest E
    Sdel=set(sorted(S,key=lambda x:(-RHO[x],x))[:dS])
    TA=[x for x in T if x not in Tdel]; EA=[x for x in E if x not in Edel]; SA=[x for x in S if x not in Sdel]
    assert len(Uk)+len(TA)+len(EA)+len(SA)==n//2+n//3-n//6+1
    a=len(TA)
    ms={'1':1,'2':2,'half':len(T)//2,'a':a,'a-1':a-1,'top':n//6,'top-1':n//6-1,'rand':rng.randint(1,n//6)}
    m=max(1,ms[m_choice])
    j=max(1,m+1-a); t=m+1-j
    if j>k or t<1 or t>a: stats['skip']=stats.get('skip',0)+1; return None
    # bridges
    if BM=='light': br=Uk[:j]
    elif BM=='heavy': br=Uk[::-1][:j]
    else: br=rng.sample(Uk,j)
    ustar=br[0]; others=br[1:]
    cand=[x for x in TA if gcd(x,ustar)==1]
    if not cand: stats['nocand']=stats.get('nocand',0)+1; stats.setdefault('nocand_ex',[]).append((n,k,r,ustar)); return False
    if BM=='light': tau=min(cand,key=lambda x:(RHO[x],x))
    else: tau=rng.choice(cand)
    rest_T=sorted([x for x in TA if x!=tau],key=lambda x:(-RHO[x],x))[:t-1]
    hv=rest_T[:(len(rest_T)+1)//2]; lt=rest_T[::-1][:len(rest_T)//2]
    inter=[ (hv[i//2] if i%2==0 else lt[i//2]) for i in range(len(rest_T))]
    # bridge path: w_1..w_j=ustar ; pad pair (last block, w_1)
    wpath=others+[ustar]            # w_1 = others[0] if j>1 else ustar
    seqT=[tau]+inter+[wpath[0]]
    dem=[('E',a_,b_) for a_,b_ in zip(seqT[:-1],seqT[1:])]
    dem+=[('L',a_,b_) for a_,b_ in zip(wpath[:-1],wpath[1:])]
    # exact degrees via inclusion-exclusion over primes of ab
    Em=np.zeros(n+1,dtype=np.int64); Em[EA]=1; ESm=Em.copy(); ESm[SA]=1
    memo={}
    def cntm(d,which):
        key=(d,which)
        if key not in memo: memo[key]=int((Em if which=='E' else ESm)[d::d].sum()) if d>1 else int((Em if which=='E' else ESm).sum())
        return memo[key]
    def deg(kind,a_,b_):
        ps=sorted(set(primes5(a_))|set(primes5(b_))); tot=0
        for mask in range(1<<len(ps)):
            d=1; s=1
            for i,p in enumerate(ps):
                if mask>>i&1: d*=p; s=-s
            tot+=s*cntm(d,kind)
        return tot
    degs=[deg(kd,a_,b_) for kd,a_,b_ in dem]
    order=sorted(range(len(dem)),key=lambda i:degs[i])
    slack=min(degs[i]-(r_+1) for r_,i in enumerate(order))
    stats['minslack']=min(stats.get('minslack',10**9),slack)
    if slack<0: stats['lemmaG_fail']=stats.get('lemmaG_fail',0)+1
    used=set(); pick=[None]*len(dem)
    EAs=EA; ELs=EA+SA
    for i in order:
        kd,a_,b_=dem[i]; pool=EAs if kd=='E' else ELs
        # scan from a random-ish start to avoid worst-case; deterministic: from front
        for v in pool:
            if v not in used and gcd(v,a_)==1 and gcd(v,b_)==1: pick[i]=v; used.add(v); break
        if pick[i] is None: stats['sdr_fail']=stats.get('sdr_fail',0)+1; return False
    nE=t
    # cycle: u* - tau - e1 - v1 - e2 ... v_{t-1} - e_t - w_1 - l_1 - w_2 ... - w_j(=u*)
    cyc=[]
    for i in range(t):
        cyc.append(seqT[i]); cyc.append(pick[i])
    for i in range(len(wpath)):
        cyc.append(wpath[i])
        if i<len(wpath)-1: cyc.append(pick[nE+i])
    Aset=set(Uk)|set(TA)|set(EA)|set(SA)
    ok=len(cyc)==len(set(cyc)) and all(v in Aset for v in cyc) and len(cyc)==2*m+1 and all(gcd(cyc[i],cyc[(i+1)%len(cyc)])==1 for i in range(len(cyc)))
    if not ok: stats['bad_cycle']=stats.get('bad_cycle',0)+1; return False
    stats['ok']=stats.get('ok',0)+1
    return True
stats={}
fails=[]
for it in range(cnt):
    n=rng.randint(nmin,nmax); q=n/6
    k=rng.choice([1,2,3,5,10,20,50,100,200,int(0.02*q),int(0.049*q)])
    k=max(1,min(k,math.ceil(0.05*q)-1))
    rmode=rng.choice(['max','zero','rand']); dEf=rng.choice([0,0.5,1.0]); mc=rng.choice(['1','2','half','a','a-1','top','top-1','rand'])
    res=run(n,k,rmode,dEf,mc,stats)
    if res is False: fails.append((n,k,rmode,dEf,mc))
print(f"n in [{nmin},{nmax}] bridges={BM} instances={cnt} stats={stats} failures={fails[:10]}")
