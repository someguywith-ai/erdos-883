#!/usr/bin/env python3
# Independent end-to-end validator for crit.c leaf boxes.
# For each leaf box (klo khi rlo rhi mlo mhi shape j) printed by `crit E n n 1`, sample random/adversarial A with
# (k,r,m) in the box, run the STRATEGY of REPORT.md with that (shape,j), and check:
#  (1) the defect partner exists, (2) the sorted actual candidate-set sizes satisfy |X|_(i) >= i (what the criterion
#  guarantees via domination), (3) a true SDR exists (bipartite matching), (4) the assembled cycle is a genuine C_{2m+1} in G(A).
import sys, random, subprocess
MODE='P'
from math import gcd

def rho(x):
    ps=[]; y=x; p=2
    while p*p<=y:
        if y%p==0:
            ps.append(p)
            while y%p==0: y//=p
        p+=1
    if y>1: ps.append(y)
    r=1.0
    for p in sorted(ps):
        if p>=5: r*=(1.0-1.0/p)
    return r

def interleave(x):  # x ascending -> H1 L1 H2 L2 ...
    L=len(x); return [x[L-1-p//2] if p%2==0 else x[(p-1)//2] for p in range(L)]

def match(sets):
    # simple augmenting-path bipartite matching; returns assignment list or None
    owner={}
    def tr(d,seen):
        for c in sets[d]:
            if c in seen: continue
            seen.add(c)
            if c not in owner or tr(owner[c],seen):
                owner[c]=d; return True
        return False
    for d in range(len(sets)):
        if not tr(d,set()): return None
    res=[None]*len(sets)
    for c,d in owner.items(): res[d]=c
    return res


from math import ceil
def P5list():
    out=[];x=5
    while len(out)<20:
        if all(x%d for d in range(2,int(x**0.5)+1)): out.append(x)
        x+=1
    return out
P5=P5list()
def Wn(n):
    p=1;w=0
    while p*P5[w]<=n: p*=P5[w]; w+=1
    return w
def W2n(n):
    best=0
    def rec(i,prod,used):
        nonlocal best
        p2=1;c2=0
        for q in P5:
            if q in used: continue
            if p2*q<=n: p2*=q; c2+=1
            else: break
        best=max(best,len(used)+c2)
        for jj in range(i,len(P5)):
            if prod*P5[jj]>n: break
            rec(jj+1,prod*P5[jj],used|{P5[jj]})
    rec(0,1,frozenset()); return best
def model_list(n,U,T,NE,shape,j,t,klo,rhi,Dmax):
    # independent re-implementation of the P-mode model list, in chain order (links, then E-demands), as in REPORT.md
    N=len(U); NT=len(T); W=Wn(n); W2=W2n(n)
    ru=lambda i: rho(U[i-1]); rt=lambda i: rho(T[i-1])
    cl=lambda x: ceil(x-1e-7)
    Ev=lambda a,b: cl(n/2*ru(a)*ru(b)-2**W2/2); Tu=lambda a,b: cl(n/6*ru(a)*ru(b)-2**W2/2)
    ETT=lambda a,b: cl(n/3*rt(a)*rt(b)-2*2**W2/3); ETU=lambda a,u: cl(n/3*rt(a)*ru(u)-2*2**W2/3)
    DE=min(Dmax,NE)
    link=lambda a,b,tt: max(0,Ev(a,b)-Dmax)+max(0,Tu(a,b)-rhi-tt)
    lam=[]
    if shape==0:
        xd=cl(n/6*ru(klo)-2**W/2)-rhi
        b=interleave(list(range(klo-j+1,klo+1))); c=[xd]+interleave(list(range(NT-rhi-t+1,NT-rhi)))
        lam+=[link(b[p],b[p+1],t) for p in range(j-1)]
        lam+=[ETT(c[p],c[p+1])-DE for p in range(t-1)]
        lam.append(ETU(c[-1],b[-1])-DE)
        return lam,('x',xd)
    y=klo-1-(N-cl(n/3*ru(klo)-2**W))
    b=interleave(list(range(klo-j+1,klo-1))+[klo])
    if shape==1:
        c=interleave(list(range(NT-rhi-t+1,NT-rhi+1)))
        lam+=[link(b[p],b[p+1],t) for p in range(len(b)-1)]
        lam.append(ETU(c[0],y)-DE); lam+=[ETT(c[p],c[p+1])-DE for p in range(t-1)]; lam.append(ETU(c[-1],b[-1])-DE)
    else:
        bb=b+[y]; lam+=[link(bb[p],bb[p+1],0) for p in range(len(bb)-1)]
    return lam,('y',y)

def model_diag(n,U,T,NE,shape,j0,t0,klo,rlo,rhi,Dmax):
    N=len(U); NT=len(T); W=Wn(n); W2=W2n(n); w=rhi-rlo
    ru=lambda i: rho(U[i-1]); rt=lambda i: rho(T[i-1]); cl=lambda x: ceil(x-1e-7)
    Ev=lambda a,b: cl(n/2*ru(a)*ru(b)-2**W2/2); Tu=lambda a,b: cl(n/6*ru(a)*ru(b)-2**W2/2)
    ETT=lambda a,b: cl(n/3*rt(a)*rt(b)-2*2**W2/3); ETU=lambda a,u: cl(n/3*rt(a)*ru(u)-2*2**W2/3)
    DE=min(Dmax,NE); tpen=rlo+t0
    link=lambda a,b: max(0,Ev(a,b)-Dmax)+max(0,Tu(a,b)-tpen)
    b=klo-j0; a=NT-rlo-t0; lam=[]
    if shape==0:
        xd=cl(n/6*ru(klo)-2**W/2)-rhi
        bc=interleave(list(range(b+1,b+j0+1))); L=t0-w-1; cc=[xd]+interleave(list(range(a+1,a+L+1)))
        lam+=[link(bc[p],bc[p+1]) for p in range(j0-1)]
        lam+=[ETT(cc[p],cc[p+1])-DE for p in range(L)]
        lam.append(ETU(cc[-1],bc[-1])-DE)
        cb=max(1,j0//2); u1,u2=min(b+cb,N),min(b+cb+1,N)
        if u1==u2 and u1>1: u1-=1
        ct=max(1,L//2); xe=min(link(u1,u2),ETT(a+ct,a+ct+1)-DE)
    else:
        y=klo-1-(N-cl(n/3*ru(klo)-2**W))
        bc=interleave(list(range(b+1,b+j0-1))+[klo]); L=t0-w; cc=interleave(list(range(a+1,a+L+1)))
        lam+=[link(bc[p],bc[p+1]) for p in range(len(bc)-1)]
        lam.append(ETU(cc[0],y)-DE); lam+=[ETT(cc[p],cc[p+1])-DE for p in range(L-1)]; lam.append(ETU(cc[-1],bc[-1])-DE)
        Lb=j0-1; cb=max(1,Lb//2); u1,u2=min(b+cb,N),min(b+cb+1,N)
        if u1==u2 and u1>1: u1-=1
        ct=max(1,L//2); t1,t2=a+ct,min(a+ct+1,NT)
        if t1==t2 and t1>1: t1-=1
        xe=min(link(u1,u2),ETT(t1,t2)-DE)
    return lam+[xe]*w

POSCHK=[0,0]
def run(n, boxes, samples, rng):
    U=[x for x in range(1,n+1) if x%6 in (1,5)]; T=[x for x in range(1,n+1) if x%6==3]
    E=[x for x in range(1,n+1) if x%6 in (2,4)]; S=[x for x in range(1,n+1) if x%6==0]
    key=lambda x:(rho(x),x)
    U.sort(key=key); T.sort(key=key)
    urank={u:i+1 for i,u in enumerate(U)}; trank={t:i+1 for i,t in enumerate(T)}
    bad=0; tested=0
    for (Dlo,Dhi,rlo,rhi,mlo,mhi,shape,jm,tm,fam,n1,n2) in boxes:
        for _ in range(samples):
            # corners are the most dangerous points; sample them often
            D=rng.choice([Dlo,Dhi,rng.randint(Dlo,Dhi)]); r=rng.choice([rlo,rhi,rng.randint(rlo,rhi)]); m=rng.choice([mlo,mhi,rng.randint(mlo,mhi)])
            k=D+r+1
            if k>len(U) or r>len(T): continue
            if fam==0: j=jm; t=m+1-j
            elif fam==1: t=tm; j=m+1-t
            else: j=jm+(r-rlo); t=tm-(r-rlo)
            # adversary
            if rng.random()<0.5: UA=U[:k]
            elif rng.random()<0.5: UA=rng.sample(U,k)
            else: UA=rng.sample(U[:min(len(U),k+3)],k)
            if rng.random()<0.6: delT=T[len(T)-r:] if r>0 else []
            else: delT=rng.sample(T,r)
            DE=min(D,len(E)) if rng.random()<0.7 else rng.randint(max(0,D-len(S)),min(D,len(E)))
            DS=D-DE
            if rng.random()<0.5:
                # delete the E/S elements coprime to the most units (adversarial-ish)
                Es=sorted(E,key=lambda e:-rho(e)); Ss=sorted(S,key=lambda e:-rho(e))
                delE=Es[:DE]; delS=Ss[:DS]
            else:
                delE=rng.sample(E,DE); delS=rng.sample(S,DS)
            TA=[x for x in T if x not in set(delT)]; EA=[x for x in E if x not in set(delE)]; SA=[x for x in S if x not in set(delS)]
            A=set(UA)|set(TA)|set(EA)|set(SA)
            assert len(A)==n-len(U)+1
            Ud=sorted(UA,key=lambda u:-urank[u]); us=Ud[0]
            TAd=sorted(TA,key=lambda x:-trank[x])
            tested+=1
            if shape==0:
                cand=[x for x in TAd if gcd(x,us)==1]
                if not cand: bad+=1; print("NO tau_def",n,k,r,m,shape,j); continue
                td=cand[0]
                bridges=Ud[:j]; b=interleave(sorted(bridges,key=lambda u:urank[u]))
                assert b[0]==us
                free=[x for x in TAd if x!=td][:t-1]; c=[td]+interleave(sorted(free,key=lambda x:trank[x]))
                block=set(c)
                dem=[]
                for p in range(j-1): dem.append(('L',b[p],b[p+1]))
                for p in range(t-1): dem.append(('E',c[p],c[p+1]))
                dem.append(('E',c[-1],b[-1]))
            else:
                cand=[u for u in Ud[1:] if gcd(u,us)==1]
                if not cand: bad+=1; print("NO u'",n,k,r,m,shape,j); continue
                up=cand[0]
                free=[u for u in Ud[1:] if u!=up][:j-2]
                b=interleave(sorted(free,key=lambda u:urank[u])+[us]); assert b[0]==us
                if shape==1:
                    c=interleave(sorted(TAd[:t],key=lambda x:trank[x])); block=set(c)
                    dem=[]
                    for p in range(len(b)-1): dem.append(('L',b[p],b[p+1]))
                    dem.append(('E',up,c[0]))
                    for p in range(t-1): dem.append(('E',c[p],c[p+1]))
                    dem.append(('E',c[-1],b[-1]))
                else:
                    block=set(); bb=b+[up]; c=[]
                    dem=[('L',bb[p],bb[p+1]) for p in range(len(bb)-1)]
            assert len(dem)==m, (len(dem),m)
            pool=set(EA)|set(SA)|(set(TA)-block)
            sets=[]
            for (ty,a,bv) in dem:
                P = EA if ty=='E' else pool
                sets.append([x for x in P if gcd(x,a)==1 and gcd(x,bv)==1])
            if MODE=='P' and fam==2:
                klo=Dlo+rlo+1
                lamm=model_diag(n,U,T,len(E),shape,jm,tm,klo,rlo,rhi,Dhi)
                POSCHK[0]+=1
                act=sorted(len(x) for x in sets); ms=sorted(lamm)
                if len(ms)!=len(act) or any(act[i]<ms[i] for i in range(len(act))): bad+=1; print("DIAG SORTED-DOM VIOL",n,k,r,m,shape,jm,tm,rlo,rhi)
                if any(ms[i]<i+1 for i in range(len(ms))): bad+=1; print("DIAG MODEL NOT GOOD",n,k,r,m)
            if MODE=='P' and m==mhi and fam<2:
                klo=Dlo+rlo+1
                lamm,(kind,thr)=model_list(n,U,T,len(E),shape,j,t,klo,rhi,Dhi)
                POSCHK[0]+=1
                if kind=='x' and trank[td]<thr: bad+=1; print("XTU VIOL",n,k,r,trank[td],thr)
                if kind=='y' and urank[up]<thr: bad+=1; print("YUU VIOL",n,k,r,urank[up],thr)
                if len(lamm)!=len(sets) or any(len(sets[i])<lamm[i] for i in range(len(sets))):
                    bad+=1; POSCHK[1]+=1; print("POSWISE VIOL",n,k,r,m,shape,j,t,[(len(sets[i]),lamm[i]) for i in range(min(len(sets),len(lamm))) if len(sets[i])<lamm[i]][:4])
                lsort=sorted(lamm)
                if any(lsort[i]<i+1 for i in range(len(lsort))): bad+=1; print("MODEL NOT GOOD (python)",n,k,r,m,shape,j,t)
            sz=sorted(len(s) for s in sets)
            if any(sz[i]<i+1 for i in range(len(sz))):
                bad+=1; print("SORTED-HALL FAIL",n,k,r,m,shape,j,sz[:8]); continue
            mt=match(sets)
            if mt is None: bad+=1; print("NO SDR",n,k,r,m,shape,j); continue
            # assemble cycle
            if shape==0:
                cyc=[us];
                # u* - c0 - e - c1 - ... - c_{t-1} - e_pad - b[-1] - l - ... - b[0]=u*
                cyc=[]
                ci=j-1
                for p in range(t):
                    cyc.append(c[p]); cyc.append(mt[ci+p])
                # bridges from b[-1] back to b[0], links between
                for p in range(j-1,-1,-1):
                    cyc.append(b[p])
                    if p>0: cyc.append(mt[p-1])
            elif shape==1:
                L=len(b)-1
                cyc=[up]
                for p in range(t):
                    cyc.append(mt[L+p]); cyc.append(c[p])
                cyc.append(mt[L+t])
                for p in range(len(b)-1,-1,-1):
                    cyc.append(b[p])
                    if p>0: cyc.append(mt[p-1])
            else:
                bb=b+[up]; cyc=[]
                for p in range(len(bb)):
                    cyc.append(bb[p])
                    if p<len(bb)-1: cyc.append(mt[p])
            ok = len(cyc)==2*m+1 and len(set(cyc))==len(cyc) and all(x in A for x in cyc) and all(gcd(cyc[i],cyc[(i+1)%len(cyc)])==1 for i in range(len(cyc)))
            if not ok: bad+=1; print("BAD CYCLE",n,k,r,m,shape,j,cyc)
    return tested,bad

if __name__=="__main__":
    nlo,nhi,samples=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); seed=int(sys.argv[4]) if len(sys.argv)>4 else 1
    rng=random.Random(seed); T=B=0
    MODE=sys.argv[5] if len(sys.argv)>5 else 'P'
    for n in range(nlo,nhi+1):
        out=subprocess.run(["./crit",MODE,str(n),str(n),"1"],capture_output=True,text=True).stdout
        boxes=[tuple(map(int,l.split()[1:])) for l in out.splitlines() if l.startswith("BOXD")]
        t,b=run(n,boxes,samples,rng); T+=t; B+=b
        print(n,"boxes",len(boxes),"tested",t,"bad",b,flush=True)
    print("TOTAL tested",T,"bad",B,"poswise-checked",POSCHK[0])
