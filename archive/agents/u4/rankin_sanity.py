"""U4 sanity (float, non-certified): Theorem R and the tail bound against real counts, x <= 1e7, at thresholds where counts are nonzero."""
import numpy as np, math
X=10**7
s=np.ones(X+1,bool); s[:2]=False
for i in range(2,int(X**.5)+1):
    if s[i]: s[i*i::i]=False
P=np.nonzero(s)[0]
lr=np.zeros(X+1); lh=np.zeros(X+1)
for p in P:
    if p<5: continue
    lr[p::p]+=math.log(1-1/p)
    if p>31: lh[p::p]+=math.log(1-1/p)
x=np.arange(X+1); U=(x%2!=0)&(x%3!=0); U[0]=False; T=(x%6==3)
def logPi(a,pmin):
    pp=P[P>=pmin].astype(float); return np.sum(np.log1p(((1-1/pp)**(-a)-1)/pp))
for d in [0.7,0.6,0.55,0.53]:
    B=min(math.exp(a*math.log(d)+logPi(a,5)) for a in np.arange(1,120,0.5))
    cu=int((U&(lr<=math.log(d))).sum()); ct=int((T&(lr<=math.log(d))).sum())
    print(f"rho<={d}: units {cu} T {ct}  vs x*B = {X*B:.1f}  (ratio units/xB = {cu/(X*B):.3g})")
for eta in [0.03,0.05,0.07]:
    B=min(math.exp(a*math.log(1-eta)+logPi(a,37)) for a in np.arange(1,400,1.0))
    cu=int((U&(lh<math.log(1-eta))).sum()); ct=int((T&(lh<math.log(1-eta))).sum())
    print(f"h_{{>31}}<1-{eta}: units {cu} T {ct}  vs x*B = {X*B:.1f}")
