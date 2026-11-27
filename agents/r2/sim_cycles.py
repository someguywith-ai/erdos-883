#!/usr/bin/env python3
"""R2 Task A: build ACTUAL cycles with the bulk model's strategy on adversarial A; verify independently.
usage: python3 sim_cycles.py nmin nmax count seed"""
import numpy as np, sys, math, random
from math import gcd
sys.setrecursionlimit(100000)
def rho(x):
    r=1.0; 
    for p in range(5,x+1,2):
        pass
    return r
SPF=None
def build_tables(n):
    global SPF
    SPF=list(range(n+1))
    for i in range(2,int(n**.5)+1):
        if SPF[i]==i:
            for j in range(i*i,n+1,i):
                if SPF[j]==j: SPF[j]=i
def rho(x):
    r=1.0
    while x>1:
        p=SPF[x]
        while x%p==0: x//=p
        if p>=5: r*=1-1/p
    return r
def match(dem,pools,allowT):
    # dem: list of (a,b,poolid) ; pools: dict poolid->list of candidate vertices; returns assignment or None
    # build adjacency
    adj=[]
    for a,b,pid in dem:
        c=[v for v in pools[pid] if gcd(v,a)==1 and gcd(v,b)==1]
        adj.append(c)
    owner={}
    order=sorted(range(len(dem)),key=lambda i:len(adj[i]))
    def aug(i,seen):
        for v in adj[i]:
            if v in seen: continue
            seen.add(v)
            if v not in owner or aug(owner[v],seen):
                owner[v]=i; return True
        return False
    for i in order:
        if not aug(i,set()): return None
    res=[None]*len(dem)
    for v,i in owner.items(): res[i]=v
    return res
TFIRST=False
def poolorder(EA,SA,TT): return (TT+EA+SA) if TFIRST else (EA+SA+TT)
def interleave(vals_desc):
    # vals sorted desc by rho ; heavy-first interleave: heavy,light,heavy,light...
    n=len(vals_desc); hv=vals_desc[:(n+1)//2]; lt=vals_desc[::-1][:n//2]
    seq=[]
    for i in range(n):
        seq.append(hv[i//2] if i%2==0 else lt[i//2])
    return seq
def try_m(n,UA,TA,EA,SA,m,allowT,stats):
    rU={u:rho(u) for u in UA}; rT={t:rho(t) for t in TA}
    Ud=sorted(UA,key=lambda u:-rU[u]); Td=sorted(TA,key=lambda t:-rT[t])
    k=len(Ud); nT=len(Td)
    if k==0: return False
    ustar=Ud[0]
    js=sorted(set([min(k,m+1)]+[int(round(x)) for x in np.linspace(1,min(k,m+1),14)]),reverse=True)
    for j in js:
        t=m+1-j
        if t<0 or t>nT or j<1: continue
        # --- defect options
        opts=[]
        if t>=1:
            tc=[tau for tau in Td if gcd(tau,ustar)==1]
            if tc: opts.append(('TU',tc[0]))
        if j>=2:
            uc=[u for u in Ud[1:] if gcd(u,ustar)==1]
            if uc: opts.append(('UU',uc[0]))
        for kind,d in opts:
            if kind=='TU':
                free=[u for u in Ud[1:j]]  # j-1 other bridges (top)
                block_rest=[x for x in Td if x!=d][:t-1]
                blockset=set([d]+block_rest)
                # bridge path: ustar, interior..., bend
                if len(free)>=2: bend=free[0]; interior=interleave(free[1:])
                elif len(free)==1: bend=free[0]; interior=[]
                else: bend=ustar; interior=[]
                bpath=[ustar]+interior+([bend] if bend is not ustar else [])
                s=interleave(block_rest)
                best=None
                for orient in (0,1):
                    ss=s[::-1] if orient else s
                    seq=[d]+ss+[bend]
                    dem=[]
                    for a,b in zip(seq[:-1],seq[1:]): dem.append((a,b,'E'))
                    nE=len(dem)
                    for a,b in zip(bpath[:-1],bpath[1:]): dem.append((a,b,'L'))
                    poolsL=poolorder(EA,SA,[x for x in TA if x not in blockset] if allowT else [])
                    r=match(dem,{'E':EA,'L':poolsL},allowT)
                    if r: best=(seq,bpath,r,nE,blockset,kind); break
                if best: return verify(n,best,m,UA,TA,EA,SA,stats,ustar,d)
            else:
                freeall=[u for u in Ud[1:] if u!=d]
                free=freeall[:j-2]
                blockall=Td[:t]; blockset=set(blockall)
                if t>=1:
                    if len(free)>=2: bend=free[0]; interior=interleave(free[1:])
                    elif len(free)==1: bend=free[0]; interior=[]
                    else: bend=ustar; interior=[]
                    bpath=[ustar]+interior+([bend] if bend is not ustar else [])
                    s=interleave(blockall)
                    for orient in (0,1):
                        ss=s[::-1] if orient else s
                        seq=[d]+ss+[bend]
                        dem=[(a,b,'E') for a,b in zip(seq[:-1],seq[1:])]; nE=len(dem)
                        for a,b in zip(bpath[:-1],bpath[1:]): dem.append((a,b,'L'))
                        poolsL=poolorder(EA,SA,[x for x in TA if x not in blockset] if allowT else [])
                        r=match(dem,{'E':EA,'L':poolsL},allowT)
                        if r: return verify(n,(seq,bpath,r,nE,blockset,kind),m,UA,TA,EA,SA,stats,ustar,d)
                else:
                    inter=interleave(free) if free else []
                    bpath=[d]+inter+[ustar]
                    dem=[(a,b,'L') for a,b in zip(bpath[:-1],bpath[1:])]
                    poolsL=poolorder(EA,SA,[x for x in TA] if allowT else [])
                    r=match(dem,{'L':poolsL},allowT)
                    if r: return verify(n,(None,bpath,r,0,set(),kind),m,UA,TA,EA,SA,stats,ustar,d)
    return False
def verify(n,best,m,UA,TA,EA,SA,stats,ustar,d):
    seq,bpath,r,nE,blockset,kind=best
    cyc=[]
    # cycle layout
    if kind=='TU':
        # u* - tau_def ... tau_t - e_t - bend ~links~ u*   (bpath = u*,...,bend ; walk it backwards from bend to u*)
        es=r[:nE]; ls=r[nE:]
        for i,v in enumerate(seq[:-1]):
            cyc.append(v)
            if i<len(es): cyc.append(es[i])
        # now seq[-1]=bend starts bridge walk back
        walk=bpath[::-1] if bpath[-1]==seq[-1] else bpath
        if len(bpath)==1: walk=[ustar]
        lk=ls[::-1]
        cyc.append(walk[0]) if len(bpath)>1 or True else None
        # careful: if bend==ustar (j=1) then walk=[ustar]
        for i in range(1,len(walk)):
            cyc.append(lk[i-1]); cyc.append(walk[i])
        # cyc now starts u*? first element is tau_def; need ustar adjacent to tau_def: cycle closes tau_def-...-ustar and wraps -> ustar adjacent to tau_def
    else:
        if seq is not None:
            es=r[:nE]; ls=r[nE:]
            for i,v in enumerate(seq[:-1]):
                cyc.append(v)
                if i<len(es): cyc.append(es[i])
            walk=bpath[::-1] if len(bpath)>1 else [ustar]
            lk=ls[::-1]
            cyc.append(walk[0])
            for i in range(1,len(walk)):
                cyc.append(lk[i-1]); cyc.append(walk[i])
        else:
            ls=r; walk=bpath
            for i,v in enumerate(walk[:-1]): cyc.append(v); cyc.append(ls[i])
            cyc.append(walk[-1])
    # ---- independent verification ----
    Aset=set(UA)|set(TA)|set(EA)|set(SA)
    ok = len(cyc)==len(set(cyc)) and all(v in Aset for v in cyc) and len(cyc)==2*m+1
    ok = ok and all(gcd(cyc[i],cyc[(i+1)%len(cyc)])==1 for i in range(len(cyc)))
    if not ok:
        stats['bad_cycle']=stats.get('bad_cycle',0)+1; return False
    # lemma 2 check
    cls=lambda x:'T' if x%6==3 else ('U' if x%2 and x%3 else ('S' if x%6==0 else 'E'))
    tcount=sum(1 for v in cyc if cls(v)=='T'); jc=sum(1 for v in cyc if cls(v)=='U')
    L=len(cyc); eTU=sum(1 for i in range(L) if {cls(cyc[i]),cls(cyc[(i+1)%L])}=={'T','U'})
    eUU=sum(1 for i in range(L) if cls(cyc[i])=='U' and cls(cyc[(i+1)%L])=='U')
    if L!=2*tcount+2*jc-eTU-eUU: stats['lemma2_viol']=stats.get('lemma2_viol',0)+1
    tlinks=[v for v in cyc if cls(v)=='T' and v not in blockset]
    stats['tlinks_used']=stats.get('tlinks_used',0)+len(tlinks)
    if any(v in blockset for v in tlinks): stats['tlink_overlap']=stats.get('tlink_overlap',0)+1
    return True
def make_A(n,rng,style):
    U=[x for x in range(1,n+1) if x%2 and x%3]; T=[x for x in range(3,n+1,6)]
    E=[x for x in range(2,n+1) if x%2==0 and x%3]; S=list(range(6,n+1,6))
    f=n//2+n//3-n//6; N=len(U)
    assert f==n-N
    kmax=min(N,len(T)+len(E)+len(S)+1)
    k=rng.randint(1,min(N,len(T)+10)) if style!='big' else rng.randint(N//3,N)
    if rng.random()<0.5: k=rng.choice([len(T)-1,len(T),len(T)+1,N//2,N,N-1,N-5,(3*N)//4])
    k=max(1,min(k,N))
    # units: lowest-rho k (adversary) or random
    if rng.random()<0.7: UA=sorted(U,key=lambda u:(rho(u),u))[:k]
    else: UA=rng.sample(U,k)
    Dtot=k-1
    r=rng.randint(0,min(Dtot,len(T)))
    if rng.random()<0.3: r=min(Dtot,len(T))
    elif rng.random()<0.3: r=0
    rest=Dtot-r
    mode=rng.choice(['heavy','random','lightE'])
    def delsel(L,c):
        c=min(c,len(L))
        if mode=='random': return set(rng.sample(L,c))
        Ls=sorted(L,key=lambda x:(-rho(x),x)); return set(Ls[:c])
    dT=delsel(T,r)
    dE=min(rest,len(E)) if rng.random()<0.8 else rng.randint(0,min(rest,len(E)))
    dS=rest-dE
    if dS>len(S): dE+=dS-len(S); dS=len(S)
    if dE>len(E): return None
    dEs=delsel(E,dE); dSs=delsel(S,dS)
    TA=[x for x in T if x not in dT]; EA=[x for x in E if x not in dEs]; SA=[x for x in S if x not in dSs]
    assert len(UA)+len(TA)+len(EA)+len(SA)==f+1,(len(UA)+len(TA)+len(EA)+len(SA),f+1)
    return UA,TA,EA,SA,k,r,dE,dS
if __name__=='__main__':
    nmin,nmax,cnt,seed=map(int,sys.argv[1:5]); rng=random.Random(seed)
    TFIRST=len(sys.argv)>5
    build_tables(nmax+10)
    tot={True:0,False:0}; fails={True:0,False:0}; stats={}; failex=[]
    for it in range(cnt):
        n=rng.randint(nmin,nmax)
        A=make_A(n,rng,rng.choice(['small','big']))
        if A is None: continue
        UA,TA,EA,SA,k,r,dE,dS=A; q=n//6
        ms=sorted(set([1,2,3,q,q//2,rng.randint(1,q),rng.randint(max(1,q-5),q),max(1,q-1)]))
        for m in ms:
            for allowT in (True,False):
                s2={}
                ok=try_m(n,UA,TA,EA,SA,m,allowT,s2)
                tot[allowT]+=1
                if not ok:
                    fails[allowT]+=1
                    if allowT and len(failex)<12: failex.append((n,k,r,dE,dS,m))
                for kk,v in s2.items(): stats[(kk,allowT)]=stats.get((kk,allowT),0)+v
    print("n in",nmin,nmax,"runs(m-instances): T-links ON",tot[True],"fail",fails[True],"| T-links OFF",tot[False],"fail",fails[False])
    print("stats",stats); print("fail examples (n,k,r,dE,dS,m) T-on:",failex)
