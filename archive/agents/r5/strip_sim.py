# Simulate the strip construction on REAL integers (cert values P0=31, eta=0.1, Z1 -> 1/2) at a given n.
import numpy as np, sys, random
n=int(sys.argv[1]) if len(sys.argv)>1 else 355617
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 0)
q=n/6
isp=np.ones(n+1,bool); isp[:2]=False
for i in range(2,int(n**.5)+1):
    if isp[i]: isp[i*i::i]=False
primes=np.nonzero(isp)[0]
rho31=np.ones(n+1); rhoL=np.ones(n+1)
for p in primes:
    if p<5: continue
    if p<=31: rho31[p::p]*=1-1/p
    else: rhoL[p::p]*=1-1/p
cert=np.maximum(0.5,0.9*rho31); cert[rhoL<0.9]=0.5          # Z1 -> 1/2 (valid since rho>=1/2 here)
true=np.ones(n+1)
for p in primes:
    if p>=5: true[p::p]*=1-1/p
assert true[1:].min()>=0.5 or n>3.7e7
W=0; pr=1
for p in (5,7,11,13,17,19,23,29,31,37):
    if pr*p<=n: pr*=p; W+=1
e=4.0**W
units=np.array([x for x in range(1,n+1) if x%2 and x%3]); T=np.arange(3,n+1,6)
cu=np.sort(cert[units]); ct=np.sort(cert[T]); nT=len(T)
def P(x):   # interleave pairs (x ascending)
    m=len(x)
    if m<2: return np.zeros(0)
    seq=np.empty(m); seq[0::2]=x[::-1][:(m+1)//2]; seq[1::2]=x[:m//2]; return seq[:-1]*seq[1:]
def check(k,r,m,D,mode):
    # adversary: U = k lowest-cert units; delete r heaviest T ; D deletions
    U=cu[:k]; TA=ct[:nT-r]
    kk=len(U); a=len(TA)
    j=min(kk,m+1); t=m+1-j
    if t>a: return None
    J=U[kk-j:]; B=TA[a-t:] if t>0 else TA[:0]     # heaviest j / heaviest t
    if mode=='plain':
        LBs=list(3*q*P(J)-e-D)+list(2*q*P(B)-e-D)
    else:   # base = heaviest N, extras = lighter ones as a run appended at the end of each path
        def seqlist(X,N):
            # X ascending; base=X[-N:], extras X[:-N] appended in run at the end
            if N>=len(X): return P(X)
            base=X[len(X)-N:]; ex=X[:len(X)-N]
            seq=np.empty(len(base)); seq[0::2]=base[::-1][:(len(base)+1)//2]; seq[1::2]=base[:len(base)//2]
            full=np.concatenate([seq,ex[::-1]]) if len(base)>0 else ex
            return full[:-1]*full[1:]
        NU=max(0,len(J)-int(0.02*q)); NT=max(0,len(B)-int(0.02*q))
        LBs=list(3*q*seqlist(J,NU)-e-D)+list(2*q*seqlist(B,NT)-e-D)
    LB=np.sort(np.maximum(0,np.array(LBs))); pos=np.arange(1,len(LB)+1)
    return (LB-pos).min()/q if len(LB) else 9
worst=(9,None)
for trial in range(300):
    kap=random.random()*1.0; k=max(1,int(kap*q)); 
    Dd=random.choice([0,0,random.randint(0,int(0.05*q))]); r=max(0,min(k-1-Dd,nT-1)); D=k-1-r
    m=random.choice([int(q),int(q),int(q*random.uniform(0.9,1.0)),random.randint(1,int(q))])
    for mode in ('plain','run'):
        v=check(k,r,m,D,mode)
        if v is not None and v<worst[0]: worst=(v,(k/q,r/q,m/q,D/q,mode))
print("n",n,"q",round(q),"W",W,"e",e,"worst real margin/q over strip-type instances:",round(worst[0],4),worst[1])
print("--- targeted scan: m=q, D=0.05q and D=0, kappa in [0.15,0.35] step 0.005")
ws=(9,None)
for kap in np.arange(0.15,0.351,0.005):
    k=int(kap*q)
    for Dd in (0,int(0.05*q)):
        r=max(0,k-1-Dd); D=k-1-r
        for mode in ('plain','run'):
            v=check(k,r,int(q),D,mode)
            if v is not None and v<ws[0]: ws=(v,(round(kap,3),Dd/q,mode))
print("worst:",ws)
