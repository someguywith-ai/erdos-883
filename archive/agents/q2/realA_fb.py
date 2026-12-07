# Q2: independent real-A test of O4's Theorem A (+Lemma 1, envelope, Lemma G => SDR) and end-to-end cycle construction.
# Independent Python re-implementation of the M-pipeline Lemma-G model list at a point (k,r,m,j) (no code shared with mono_final.c).
import sys, random
from math import gcd, floor
from fractions import Fraction as Fr
EXTRA=3
def p5(x):
    ps=[]; y=x; p=2
    while p*p<=y:
        if y%p==0:
            ps.append(p)
            while y%p==0: y//=p
        p+=1
    if y>1: ps.append(y)
    return [p for p in ps if p>=5]
def rho(x):
    r=Fr(1)
    for p in p5(x): r*=Fr(p-1,p)
    return r
def interleave_idx(m):   # position i -> sorted index (0=lowest): top, low, 2nd top, 2nd low, ...
    return [(m-1-i//2) if i%2==0 else (i-1)//2 for i in range(m)]
class Ctx:
    def __init__(s,n):
        s.n=n
        key=lambda x:(rho(x),x)
        s.U=sorted([x for x in range(1,n+1) if x%6 in (1,5)],key=key)
        s.T=sorted([x for x in range(1,n+1) if x%6==3],key=key)
        s.Ev=[x for x in range(1,n+1) if x%2==0]; s.E=[x for x in s.Ev if x%3]; s.S=[x for x in s.Ev if x%3==0]
        s.N=len(s.U); s.nT=len(s.T); s.nE=len(s.E); s.q=n//6
        s.ur={u:i for i,u in enumerate(s.U)}; s.tr={t:i for i,t in enumerate(s.T)}
        g=lambda P,a,b: sum(1 for x in P if gcd(x,a*b)==1)
        N,nT=s.N,s.nT
        s.gev=[[g(s.Ev,s.U[i],s.U[j]) for j in range(N)] for i in range(N)]
        s.gtt=[[g(s.T,s.U[i],s.U[j]) for j in range(N)] for i in range(N)]
        s.gE=[[g(s.E,s.T[i],s.T[j]) for j in range(nT)] for i in range(nT)]
        INF=10**9
        def env(G,L):
            M=[[INF]*(L+1) for _ in range(L+1)]
            for i in range(L-1,-1,-1):
                for j in range(L-1,-1,-1):
                    v=G[i][j] if i!=j else INF
                    M[i][j]=min(v,M[i+1][j],M[i][j+1])
            return M
        s.Mev=env(s.gev,N); s.Mtt=env(s.gtt,N); s.ME=env(s.gE,nT)
        om=lambda x: 2**len(p5(x))
        s.GU=[max(om(s.U[a]) for a in range(i,N)) for i in range(N)]
        s.GT=[max(om(s.T[a]) for a in range(i,nT)) for i in range(nT)] if nT else []
        s.RU=[rho(u) for u in s.U]; s.RT=[rho(t) for t in s.T]
    def lbev(s,i,j): return max(floor(Fr(s.n,2)*s.RU[i]*s.RU[j]-s.GU[i]*s.GU[j]), s.Mev[i][j])
    def lbtt(s,i,j): return max(floor(s.nT*s.RU[i]*s.RU[j]-s.GU[i]*s.GU[j]), s.Mtt[i][j])
    def lbE(s,i,j):  return max(floor(s.nE*s.RT[i]*s.RT[j]-2*s.GT[i]*s.GT[j]), s.ME[i][j])
    def model(s,k,r,j,t):
        D=k-1-r; DE=min(D,s.nE); pen=r+t; L=[]
        if j>=2:
            sq=[k-j+x for x in interleave_idx(j)]
            for i in range(j-1):
                a,b=sq[i],sq[i+1]; L.append(max(0,s.lbev(a,b)-D)+max(0,s.lbtt(a,b)-pen))
        if t>=2:
            sq=[s.nT-r-t+x for x in interleave_idx(t)]
            for i in range(t-1):
                a,b=sq[i],sq[i+1]; L.append(max(0,s.lbE(a,b)-DE))
        return L
def goodG(L):
    Ls=sorted(L); return all(Ls[i]-(i+1)>=EXTRA for i in range(len(Ls)))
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
def run(n,samples,rng,stats):
    C=Ctx(n); N,nT,q=C.N,C.nT,C.q
    # M1 check (Lemma-G part): pass at m=q => pass at each 2<=m<q (some j)
    def passj(k,r,m):
        out=[]
        for j in range(min(k,m+1),max(1,m+1-(nT-r))-1,-1):
            t=m+1-j
            if t<0 or t>nT-r: continue
            if goodG(C.model(k,r,j,t)): out.append(j)
        return out
    for k in range(2,N+1):
        for r in range(0,min(k-1,nT)+1):
            if k-1-r>len(C.Ev): continue
            if passj(k,r,q):
                for m in range(2,q):
                    stats['m1chk']+=1
                    if not passj(k,r,m): stats['m1viol']+=1; print('M1 VIOL',n,k,r,m)
    for _ in range(samples):
        k=rng.randint(2,N); r=rng.randint(0,min(k-1,nT)); D=k-1-r
        if D>len(C.Ev): continue
        m=rng.choice([q,q,rng.randint(2,q)]) if q>=2 else None
        if m is None: continue
        js=passj(k,r,m)
        if not js: stats['modelfail']+=1; continue
        j=rng.choice([js[0],rng.choice(js)]); t=m+1-j
        # adversarial A
        z=rng.random()
        if z<0.4: UA=C.U[:k]
        elif z<0.7: UA=rng.sample(C.U[:min(N,k+4)],k)
        else: UA=rng.sample(C.U,k)
        delT=C.T[nT-r:] if rng.random()<0.5 else rng.sample(C.T,r)
        DE=rng.randint(max(0,D-len(C.S)),min(D,C.nE)); DS=D-DE
        if rng.random()<0.5:
            delE=sorted(C.E,key=lambda e:-rho(e))[:DE]; delS=sorted(C.S,key=lambda e:-rho(e))[:DS]
        else: delE=rng.sample(C.E,DE); delS=rng.sample(C.S,DS)
        sT=set(delT); TA=[x for x in C.T if x not in sT]; EvA=[x for x in C.Ev if x not in set(delE)|set(delS)]; EA=[x for x in EvA if x%3]
        A=set(UA)|set(TA)|set(EvA)
        assert len(A)==n-N+1
        Us=sorted(UA,key=lambda u:C.ur[u]); TAs=sorted(TA,key=lambda x:C.tr[x])
        top=Us[k-j:]; b=[top[x] for x in interleave_idx(j)]
        blk=TAs[len(TAs)-t:] if t>0 else []; c=[blk[x] for x in interleave_idx(t)]
        bset=set(c)
        pool=[x for x in EvA]+[x for x in TA if x not in bset]
        sets=[]
        for i in range(j-1): sets.append([x for x in pool if gcd(x,b[i]*b[i+1])==1])
        for i in range(t-1): sets.append([x for x in EA if gcd(x,c[i]*c[i+1])==1])
        L=C.model(k,r,j,t); stats['cfg']+=1
        if len(L)!=len(sets) or any(len(sets[i])<L[i] for i in range(len(L))):
            stats['posviol']+=1; print('POSWISE VIOL',n,k,r,m,j,t,[(len(sets[i]),L[i]) for i in range(len(L)) if len(sets[i])<L[i]][:3]); continue
        sz=sorted(len(x) for x in sets)
        if any(sz[i]<i+1+EXTRA for i in range(len(sz))): stats['hallviol']+=1; print('REAL HALL VIOL',n,k,r,m,j,t); continue
        # end-to-end: cycle  b0 -(direct)- c0 -E- c1 ... c_{t-1} -pad E- b_{j-1} -link- ... -link- b0   (t>=1)
        #             or t=0: pure bridge chain closed by direct edge b_{j-1}-b0 (UU defect)
        found=False
        orients=[(b,c),(b[::-1],c),(b,c[::-1]),(b[::-1],c[::-1])]
        # allow swapping the block's first T for any T_A element (outside block) coprime to the bridge end (defect search)
        for bb,cc in orients:
            if found: break
            if t==0:
                if j>=3 and gcd(bb[0],bb[-1])==1:
                    S2=[[x for x in pool if gcd(x,bb[i]*bb[i+1])==1] for i in range(j-1)]
                    mt=match(S2)
                    if mt:
                        cyc=[]
                        for i in range(j):
                            cyc.append(bb[i])
                            if i<j-1: cyc.append(mt[i])
                        found=(cyc,'UU')
                continue
            alts=[cc]+[[x]+cc[1:] for x in TAs[::-1] if x not in bset and gcd(x,bb[0])==1][:5]
            for c2 in alts:
                if gcd(bb[0],c2[0])!=1: continue
                bs2=set(c2); pool2=EvA+[x for x in TA if x not in bs2]
                S2=[[x for x in pool2 if gcd(x,bb[i]*bb[i+1])==1] for i in range(j-1)]
                S2+=[[x for x in EA if gcd(x,c2[i]*c2[i+1])==1] for i in range(t-1)]
                S2.append([x for x in EA if gcd(x,c2[-1]*bb[-1])==1])
                mt=match(S2)
                if mt is None: continue
                cyc=[bb[0]]
                for i in range(t):
                    cyc.append(c2[i]); cyc.append(mt[j-1+i])
                for i in range(j-1,0,-1):
                    cyc.append(bb[i]); cyc.append(mt[i-1])
                found=(cyc,'TU'); break
        if not found:
            stats['nocycle']+=1; stats['nocycle_t0' if t==0 else 'nocycle_t>0']=stats.get('nocycle_t0' if t==0 else 'nocycle_t>0',0)+1
            if t==0:
                alt=[jj for jj in js if m+1-jj>=1]
                stats['t0_has_t1_alternative']=stats.get('t0_has_t1_alternative',0)+(1 if alt else 0)
            continue
        cyc=found[0]
        ok=len(cyc)==2*m+1 and len(set(cyc))==len(cyc) and all(x in A for x in cyc) and all(gcd(cyc[i],cyc[(i+1)%len(cyc)])==1 for i in range(len(cyc)))
        if not ok: stats['badcycle']+=1; print('BAD CYCLE',n,k,r,m,j,t,cyc)
        else: stats['cycleok']+=1
if __name__=='__main__':
    lo,hi,samp,seed=map(int,sys.argv[1:5]); rng=random.Random(seed)
    stats=dict(cfg=0,posviol=0,hallviol=0,cycleok=0,nocycle=0,badcycle=0,modelfail=0,m1chk=0,m1viol=0)
    for n in range(lo,hi+1):
        run(n,samp,rng,stats); print(n,stats,flush=True)
    print('TOTAL',stats)
