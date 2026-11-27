#!/usr/bin/env python3
# Q1: adversarial real-A tests of the C(n) strategy (own implementation).
# For each sampled A (|A|=f(n)+1) and every m<=n/6: pick the option (shape,j) that crit assigned to the box containing
# (D,r,m) (from `crit E n n 1` BOXD lines) and also the first option my pointwise mode-E model accepts; run the strategy on
# the REAL A; check (a) forced vertex exists with rank >= model threshold, (b) each real candidate count >= the pointwise
# model entry at the same position, (c) a real SDR exists, (d) the assembled cycle is a genuine C_{2m+1} in G(A).
import sys, random, subprocess
from math import gcd
from fractions import Fraction

def primes5(x):
    ps=[]; y=x; p=2
    while p*p<=y:
        if y%p==0:
            ps.append(p)
            while y%p==0: y//=p
        p+=1
    if y>1: ps.append(y)
    return [p for p in ps if p>=5]
def rho(x):
    r=Fraction(1)
    for p in primes5(x): r*=Fraction(p-1,p)
    return r
def ilv(x):
    L=len(x); o=[]; lo,hi=0,L-1
    for p in range(L):
        if p%2: o.append(x[lo]); lo+=1
        else: o.append(x[hi]); hi-=1
    return o
def match(sets):
    owner={}
    def tr(d,seen):
        for c in sets[d]:
            if c in seen: continue
            seen.add(c)
            if c not in owner or tr(owner[c],seen): owner[c]=d; return True
        return False
    for d in range(len(sets)):
        if not tr(d,set()): return None
    res=[None]*len(sets)
    for c,d in owner.items(): res[d]=c
    return res

class Model:
    def __init__(s,n):
        s.n=n
        key=lambda x:(rho(x),x)
        s.U=sorted([x for x in range(1,n+1) if x%6 in (1,5)],key=key)
        s.T=sorted([x for x in range(1,n+1) if x%6==3],key=key)
        s.E=[x for x in range(1,n+1) if x%6 in (2,4)]; s.S=[x for x in range(1,n+1) if x%6==0]
        s.N,s.NT,s.NE=len(s.U),len(s.T),len(s.E); s.q=n//6
        s.ur={u:i+1 for i,u in enumerate(s.U)}; s.tr={t:i+1 for i,t in enumerate(s.T)}
        N,NT=s.N,s.NT; INF=10**9; ev=[x for x in range(2,n+1,2)]
        def sm(f,ra,rb,same):
            t=[[INF]*(rb+2) for _ in range(ra+2)]
            for a in range(1,ra+1):
                for b in range(1,rb+1):
                    if same and a==b: continue
                    t[a][b]=f(a,b)
            for a in range(ra,0,-1):
                for b in range(rb,0,-1):
                    t[a][b]=min(t[a][b],t[a+1][b],t[a][b+1])
            return t
        U,T=s.U,s.T
        s.Ev=sm(lambda a,b: sum(1 for x in ev if gcd(x,U[a-1]*U[b-1])==1),N,N,True)
        s.Tu=sm(lambda a,b: sum(1 for x in T if gcd(x,U[a-1]*U[b-1])==1),N,N,True)
        s.ETT=sm(lambda a,b: sum(1 for x in s.E if gcd(x,T[a-1]*T[b-1])==1),NT,NT,True)
        s.ETU=sm(lambda a,b: sum(1 for x in s.E if gcd(x,T[a-1]*U[b-1])==1),NT,N,False)
        # X[k][r], Y[k]
        s.X=[[INF]*(NT+2) for _ in range(N+2)]
        for R in range(1,N+1):
            cl=[a for a in range(NT,0,-1) if gcd(T[a-1],U[R-1])==1]
            for r in range(NT+1):
                v=cl[r] if r<len(cl) else 0
                for k in range(1,R+1): s.X[k][r]=min(s.X[k][r],v)
        s.Y=[INF]*(N+2)
        for R in range(1,N+1):
            u=U[R-1]; NC=[0]*(R+2)
            for c in range(R-1,0,-1): NC[c]=NC[c+1]+(gcd(U[c-1],u)>1)
            for k in range(1,R+1):
                if NC[1]>=k-1: v=0
                else:
                    v=0
                    for c in range(1,R):
                        if gcd(U[c-1],u)==1 and c+NC[c+1]>=k-1: v=c; break
                s.Y[k]=min(s.Y[k],v)
    def lam(s,shape,j,t,D,r,m):
        k=D+r+1; DE=min(D,s.NE); NT=s.NT; L=[]
        lk=lambda a,b,pen: max(0,s.Ev[a][b]-D)+max(0,s.Tu[a][b]-pen)
        if shape==0:
            X=s.X[k][r]
            if X<1 or not(1<=j<=k and 1<=t<=NT-r): return None
            b=ilv(list(range(k-j+1,k+1))); c=[X]+ilv(list(range(NT-r-t+1,NT-r)))
            L=[lk(b[p],b[p+1],r+t) for p in range(j-1)]+[s.ETT[c[p]][c[p+1]]-DE for p in range(t-1)]+[s.ETU[c[-1]][b[-1]]-DE]
            return L,X
        Y=s.Y[k]
        if Y<1: return None
        if shape==1:
            if not(2<=j<=k and 1<=t<=NT-r): return None
            b=ilv(list(range(k-j+1,k-1))+[k]); c=ilv(list(range(NT-r-t+1,NT-r+1)))
            L=[lk(b[p],b[p+1],r+t) for p in range(len(b)-1)]+[s.ETU[c[0]][Y]-DE]+[s.ETT[c[p]][c[p+1]]-DE for p in range(t-1)]+[s.ETU[c[-1]][b[-1]]-DE]
            return L,Y
        if not(2<=j<=k and t==0): return None
        b=ilv(list(range(k-j+1,k-1))+[k])+[Y]
        return [lk(b[p],b[p+1],r) for p in range(len(b)-1)],Y
    @staticmethod
    def good(L): return all(v>=i+1 for i,v in enumerate(sorted(L)))
    def firstopt(s,D,r,m):
        k=D+r+1
        if m+1<=k:
            z=s.lam(2,m+1,0,D,r,m)
            if z and s.good(z[0]): return (2,m+1,0)
        for j in range(1,min(m,k)+1):
            t=m+1-j
            for sh in (0,1):
                z=s.lam(sh,j,t,D,r,m)
                if z and s.good(z[0]): return (sh,j,t)
        return None

def run_strategy(M,A_U,A_T,A_E,A_S,shape,j,t,m):
    ur,tr=M.ur,M.tr
    Ud=sorted(A_U,key=lambda u:-ur[u]); us=Ud[0]; TAd=sorted(A_T,key=lambda x:-tr[x])
    if shape==0:
        cand=[x for x in TAd if gcd(x,us)==1]
        if not cand: return None,'no tau_def'
        td=cand[0]; forced=tr[td]
        b=ilv(sorted(Ud[:j],key=lambda u:ur[u]))
        rest=[x for x in TAd if x!=td][:t-1]
        c=[td]+ilv(sorted(rest,key=lambda x:tr[x])); block=set(c)
        dem=[('L',b[p],b[p+1]) for p in range(j-1)]+[('E',c[p],c[p+1]) for p in range(t-1)]+[('E',c[-1],b[-1])]
    else:
        cand=[u for u in Ud[1:] if gcd(u,us)==1]
        if not cand: return None,"no u'"
        up=cand[0]; forced=ur[up]
        free=[u for u in Ud[1:] if u!=up][:j-2]
        b=ilv(sorted(free,key=lambda u:ur[u])+[us])
        if shape==1:
            c=ilv(sorted(TAd[:t],key=lambda x:tr[x])); block=set(c)
            dem=[('L',b[p],b[p+1]) for p in range(len(b)-1)]+[('E',up,c[0])]+[('E',c[p],c[p+1]) for p in range(t-1)]+[('E',c[-1],b[-1])]
        else:
            c=[]; block=set(); bb=b+[up]
            dem=[('L',bb[p],bb[p+1]) for p in range(len(bb)-1)]
    pool=set(A_E)|set(A_S)|(set(A_T)-block)
    sets=[[x for x in (A_E if ty=='E' else pool) if gcd(x,a)==1 and gcd(x,bv)==1] for (ty,a,bv) in dem]
    return (us,b,c,dem,sets,forced, (up if shape else td)),None

def assemble(shape,us,b,c,mt,fv,j,t):
    if shape==0:
        cyc=[]
        for p in range(t): cyc+= [c[p], mt[j-1+p]]
        for p in range(j-1,-1,-1):
            cyc.append(b[p])
            if p>0: cyc.append(mt[p-1])
        return cyc
    up=fv
    if shape==1:
        Lb=len(b)-1; cyc=[up]
        for p in range(t): cyc+=[mt[Lb+p],c[p]]
        cyc.append(mt[Lb+t])
        for p in range(len(b)-1,-1,-1):
            cyc.append(b[p])
            if p>0: cyc.append(mt[p-1])
        return cyc
    bb=b+[up]; cyc=[]
    for p in range(len(bb)):
        cyc.append(bb[p])
        if p<len(bb)-1: cyc.append(mt[p])
    return cyc

def boxes_for(n):
    out=subprocess.run(["./crit","E",str(n),str(n),"1"],capture_output=True,text=True).stdout
    bx=[]
    for l in out.splitlines():
        if l.startswith("BOXD"): bx.append(tuple(map(int,l.split()[1:11])))
    return bx
def claimed(bx,D,r,m):
    for (Dlo,Dhi,rlo,rhi,mlo,mhi,sh,jm,tm,fam) in bx:
        if Dlo<=D<=Dhi and rlo<=r<=rhi and mlo<=m<=mhi:
            if sh==2: return (2,m+1,0)
            if fam==0: return (sh,jm,m+1-jm)
            if fam==1: return (sh,m+1-tm,tm)
            return (sh,jm+(r-rlo),tm-(r-rlo))
    return None

def sample_A(M,rng):
    N,NT,NE=M.N,M.NT,M.NE; U,T,E,S=M.U,M.T,M.E,M.S
    mode=rng.random()
    k=rng.choice([1,2,3,NT-1,NT,NT+1,N//2,N-2,N-1,N,rng.randint(1,N),rng.randint(1,N)]); k=max(1,min(N,k))
    r=rng.choice([0,k-1,rng.randint(0,k-1),min(k-1,NT),rng.randint(0,min(k-1,NT))]); r=max(0,min(r,k-1,NT))
    D=k-1-r
    # units
    c=rng.random()
    if c<0.5: UA=U[:k]                                  # lowest-rank units
    elif c<0.7: UA=rng.sample(U,k)
    elif c<0.85: UA=rng.sample(U[:min(N,k+4)],k)
    else:
        # sabotage u': top unit plus units sharing a prime with it, then lowest
        top=rng.choice(U[k-1:]) ; sh=[u for u in U if u!=top and gcd(u,top)>1]
        rng.shuffle(sh); pick=[top]+sh[:k-1]
        pick+= [u for u in U if u not in pick][:k-len(pick)]
        UA=pick[:k]
    us=max(UA,key=lambda u:M.ur[u])
    # T deletions
    c=rng.random()
    if c<0.4: dT=T[NT-r:] if r else []
    elif c<0.7:
        cop=[x for x in sorted(T,key=lambda x:-M.tr[x]) if gcd(x,us)==1]; oth=[x for x in sorted(T,key=lambda x:-M.tr[x]) if gcd(x,us)>1]
        dT=(cop+oth)[:r]                                 # sabotage tau_def
    else: dT=rng.sample(T,r)
    DE=min(D,NE) if rng.random()<0.7 else rng.randint(max(0,D-len(S)),min(D,NE))
    DS=D-DE
    c=rng.random()
    top=sorted(UA,key=lambda u:-M.ur[u])[:6]
    if c<0.4: delE=sorted(E,key=lambda e:-rho(e))[:DE]; delS=sorted(S,key=lambda e:-rho(e))[:DS]
    elif c<0.7:
        sc=lambda e: -sum(1 for u in top if gcd(e,u)==1)
        delE=sorted(E,key=sc)[:DE]; delS=sorted(S,key=sc)[:DS]
    else: delE=rng.sample(E,DE); delS=rng.sample(S,DS)
    sT,sE,sS=set(dT),set(delE),set(delS)
    return UA,[x for x in T if x not in sT],[x for x in E if x not in sE],[x for x in S if x not in sS],D,r

def main():
    nlo,nhi,samples,seed=map(int,sys.argv[1:5]); rng=random.Random(seed)
    tot=dict(inst=0,forced_viol=0,pos_viol=0,nosdr=0,badcyc=0,noopt=0,claim_none=0)
    step=int(sys.argv[5]) if len(sys.argv)>5 else 1
    for n in range(nlo,nhi+1,step):
        M=Model(n); bx=boxes_for(n); f=n-M.N
        for _ in range(samples):
            UA,TA,EA,SA,D,r=sample_A(M,rng)
            A=set(UA)|set(TA)|set(EA)|set(SA); assert len(A)==f+1
            for m in range(1,M.q+1):
                opts=set()
                o1=claimed(bx,D,r,m); o2=M.firstopt(D,r,m)
                if o1 is None: tot['claim_none']+=1
                else: opts.add(o1)
                if o2 is None: tot['noopt']+=1
                else: opts.add(o2)
                for (sh,j,t) in opts:
                    tot['inst']+=1
                    z=M.lam(sh,j,t,D,r,m)
                    if z is None: tot['forced_viol']+=1; print("MODEL NONE",n,D,r,m,sh,j,t); continue
                    lam,thr=z
                    res,err=run_strategy(M,UA,TA,EA,SA,sh,j,t,m)
                    if res is None: tot['forced_viol']+=1; print("FORCED MISSING",n,D,r,m,sh,j,t,err); continue
                    us,b,c,dem,sets,forced,fv=res
                    if forced<thr: tot['forced_viol']+=1; print("FORCED RANK",n,D,r,m,sh,forced,thr)
                    if len(sets)!=m or len(lam)!=m: print("LEN BUG",n,len(sets),len(lam),m); sys.exit(1)
                    if any(len(sets[i])<lam[i] for i in range(m)):
                        tot['pos_viol']+=1; print("POS VIOL",n,D,r,m,sh,j,t,[(i,len(sets[i]),lam[i]) for i in range(m) if len(sets[i])<lam[i]][:3])
                    mt=match(sets)
                    if mt is None: tot['nosdr']+=1; print("NO SDR",n,D,r,m,sh,j,t); continue
                    cyc=assemble(sh,us,b,c,mt,fv,j,t)
                    ok=len(cyc)==2*m+1 and len(set(cyc))==len(cyc) and all(x in A for x in cyc) and all(gcd(cyc[i],cyc[(i+1)%len(cyc)])==1 for i in range(len(cyc)))
                    if not ok: tot['badcyc']+=1; print("BAD CYCLE",n,D,r,m,sh,j,t,cyc)
        print(n,tot,flush=True)
    print("TOTAL",tot)
main()
