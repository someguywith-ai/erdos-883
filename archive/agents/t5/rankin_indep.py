import numpy as np, mpmath as mp
mp.mp.dps=50
X=10**7
s=np.ones(X+1,bool); s[:2]=False
for i in range(2,int(X**.5)+1):
    if s[i]: s[i*i::i]=False
P=np.nonzero(s)[0]
def logPi(a,pmin,X=X):
    a=mp.mpf(a); tot=mp.mpf(0)
    for p in P:
        p=int(p)
        if p<pmin: continue
        t=mp.mpf(1)/p
        tot+=mp.log1p(((1-t)**(-a)-1)*t)
    tail=a/X*(1-mp.mpf(1)/X)**(-(a+1))   # sum_{p>X} a p^-2 (1-1/X)^-(a+1), sum_{n>X}n^-2<1/X
    return tot+tail
def rep(name,delta,a,pmin):
    v=mp.mpf(a)*mp.log(delta)+logPi(a,pmin)
    print(name,a,mp.nstr(mp.e**v,8))
for a in (190.15,):
    v=a*mp.log(mp.mpf('0.9'))+logPi(a,37); print("tail31 a=",a,mp.nstr(mp.e**v,8))
a=253.87; v=a*mp.log(mp.mpf('0.92'))+logPi(a,47); print("tail43 a=",a,mp.nstr(mp.e**v,8))
a=68.59; v=a*mp.log(mp.mpf('0.5'))+logPi(a,5); print("f(1/2) a=",a,mp.nstr(mp.e**v,8))
v=69*mp.log(mp.mpf('0.5'))+logPi(70,5); print("sup B/d a=70",mp.nstr(mp.e**v,8))
for d,a in [(.8,7),(.7,14),(.6,29),(.55,45),(.5,70)]:
    rep("B(%s)"%d,mp.mpf(d),a,5)
# brute density: fraction of x<=N with rho_{>=5}(x)<delta  (exact via sieve of rho)
N=10**7
rho=np.ones(N+1)
for p in P[P>=5]:
    p=int(p)
    if p>N: break
    rho[p::p]*=(1-1/p)
for d in (.8,.7,.6,.55,.5):
    print("brute density rho<%.2f up to 1e7:"%d, (rho[1:]<d).sum()/N)
print("min rho",rho[1:].min())
