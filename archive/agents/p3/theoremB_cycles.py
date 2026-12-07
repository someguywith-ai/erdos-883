"""P3: explicit construction of C_{2m+1} (all m<=q) for A=(A0\\D) u U, small k, following the
proof of Theorem B' in REPORT.md.  Every cycle is verified directly (distinct, in A, consecutive coprime,
length 2m+1).  Adversarial (U,D) families.  Usage: python3 theoremB_cycles.py n [mstep]"""
import sys, random
from math import gcd
from u2_table import sieve, U2, P3, pow3
def run(n, U, D, mstep=1, check_bound=True):
    q=n//6; Dset=set(D); assert len(Dset)==len(D)
    units=[x for x in range(1,n+1) if x%2 and x%3]
    assert all(u in units for u in U) and len(set(U))==len(U)
    k=len(U); assert len(D)<=k-1
    A=set(x for x in range(1,n+1) if (x%2==0 or x%3==0) and x not in Dset)|set(U)
    TA=[x for x in range(3,n+1,6) if x in A]
    r=(n+3)//6-len(TA); DE=sum(1 for x in D if x%2==0 and x%3)
    IS=sieve(n); pool=set(2*p for p in range(n//3+1,n//2+1) if IS[p] and 3*p>n)
    u1=U[0]
    # socket sigma
    sig=None
    x=3
    while x<=n:
        if x in A: sig=x;break
        x*=3
    if sig is None:
        for p in range(n//5+1,n//3+1):
            if IS[p] and 5*p>n and p!=u1 and 3*p in A: sig=3*p;break
    if sig is None:
        sig=next((t for t in TA if gcd(t,u1)==1),None); assert sig is not None,'no socket'
    rest=[t for t in TA if t!=sig]
    tmax=min(q,len(TA))
    chain=[sig]+rest[:tmax-1]
    # connectors for full chain
    used=set(); conn=[None]*(len(chain)-1); need=[]
    for i in range(len(chain)-1):
        a,b=chain[i],chain[i+1]
        if i>0 and b-a==6:
            cands=[c for c in (a+1,a+5) if c in A and gcd(c,a)==1 and gcd(c,b)==1]
            np_=[c for c in cands if c not in pool]
            if np_: conn[i]=np_[0]; continue
            if cands: conn[i]=cands[0]; used.add(cands[0]); continue
        need.append(i)
    avail=sorted(pool&A-used)
    nd_gap=len(need)
    if check_bound:
        # accounting lemmas of the proof (Lemma B2, B3 in REPORT.md)
        assert len(avail)>=U2(n)[0]-DE, ('pool accounting',len(avail),U2(n)[0],DE)
        assert nd_gap<=r+1+DE+1, ('demand accounting',nd_gap,r,DE)
    for i in need:
        assert avail, 'pool exhausted on gap demands'
        conn[i]=avail.pop()
    stats=dict(n=n,k=k,r=r,DE=DE,U2=U2(n)[0],gapdem=nd_gap,availafter=len(avail),sig=sig)
    nm=0
    for m in list(range(1,q+1,mstep))+[q]:
        j=max(1,m+1-len(TA)); t=m+1-j
        assert 1<=j<=k and 1<=t<=len(TA)
        cyc=[u1]
        for i in range(t):
            cyc.append(chain[i])
            if i<t-1: cyc.append(conn[i])
        av=[c for c in avail]
        # pad between chain[t-1] and next bridge (u2 or u1 if j==1)
        br=U[1:j]
        nxt=br[0] if j>=2 else u1
        e0=next(c for c in av if gcd(c,nxt)==1); av.remove(e0); cyc.append(e0)
        for i,u in enumerate(br):
            cyc.append(u); v=br[i+1] if i+1<len(br) else u1
            w=next(c for c in av if gcd(c,u)==1 and gcd(c,v)==1); av.remove(w); cyc.append(w)
        L=len(cyc)
        assert L==2*m+1,(L,m)
        assert len(set(cyc))==L and all(c in A for c in cyc)
        assert all(gcd(cyc[i],cyc[(i+1)%L])==1 for i in range(L))
        nm+=1
    stats['m_checked']=nm
    return stats

def adversaries(n,k,seed):
    rnd=random.Random(seed); IS=sieve(n)
    units=[x for x in range(1,n+1) if x%2 and x%3]
    poolp=[p for p in range(n//3+1,n//2+1) if IS[p] and 3*p>n]
    p3=[3*p for p in range(n//5+1,n//3+1) if IS[p] and 5*p>n]
    pw3=[];x=3
    while x<=n: pw3.append(x);x*=3
    m5=[u for u in units if u%5==0]
    partners=[]
    for p in poolp:
        c=2*p
        partners.append(c+4 if c%6==4 else c-4)
    small_conn=[x for x in range(4,n+1,6)][:5*k]  # t+1 connectors of small gaps
    Ufam={'poolprimes':(poolp+units[::-1])[:k],'mult5':(m5+units)[:k],'random':rnd.sample(units,k),
          'p3primes':([p//3 for p in p3]+units)[:k]}
    out=[]
    for un,U in Ufam.items():
        U=list(dict.fromkeys(U))[:k]
        Dfam={
         'pow3+P3':(pw3+p3)[:k-1],
         'holes':(pw3+[x for x in range(15,n+1,12)])[:k-1],
         'partners':[x for x in partners if x<=n][:k-1],
         'poolelts':[2*p for p in poolp][:k-1],
         'gapconn':(pw3[:1]+[x for g in range(9,n,6) for x in (g+1,g+5)])[:k-1],
         'mixed':(pw3+[2*p for p in poolp[:k//3]]+[x for x in partners][:k//3]+[x for x in range(15,n+1,12)])[:k-1],
         'trap':(pw3[:1]+[c for g in range(9,n,6) for c in [[x for x in (g+1,g+5) if gcd(x,g)==1 and gcd(x,g+6)==1]] if len(c)==1 for c in c])[:k-1],
         'trap+holes':(pw3+[y for z in zip([x for x in range(15,n+1,12)],[c[0] for g in range(9,n,6) for c in [[x for x in (g+1,g+5) if gcd(x,g)==1 and gcd(x,g+6)==1]] if len(c)==1]) for y in z])[:k-1],
         'random':rnd.sample([x for x in range(1,n+1) if x%2==0 or x%3==0],k-1),
        }
        for dn,D in Dfam.items():
            D=list(dict.fromkeys(D))[:k-1]
            out.append((un,dn,U,D))
    return out

if __name__=='__main__':
    n=int(sys.argv[1]); mstep=int(sys.argv[2]) if len(sys.argv)>2 else 1
    u2=U2(n)[0]; kB=u2//4; kB2=(u2-3)//2
    ks=sorted(set([2,3,max(2,kB//2),kB,max(2,(kB+kB2)//2),kB2])) if kB2>=2 else []
    print('n',n,'U2',u2,'kB(transcript)',kB,"kB'(this report)",kB2,'ks',ks,flush=True)
    nins=0
    for k in ks:
        for seed,(un,dn,U,D) in enumerate(adversaries(n,k,k)):
            st=run(n,U,D,mstep)
            nins+=1
            print(k,un,dn,st,flush=True)
    print('instances',nins,'ALL OK')
