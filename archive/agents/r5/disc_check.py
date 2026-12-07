import numpy as np, sys
sys.argv=[sys.argv[0]]
from strip_exact import UV,UC,TV,TC,margin
from fractions import Fraction as Fr
Uv=np.array([float(v) for v in UV]); Uc=np.array([float(c) for c in UC]); Tv=np.array([float(v) for v in TV]); Tc=np.array([float(c) for c in TC])
def vec(V,C,N,q):
    s=np.arange(1,N+1)/q
    idx=np.minimum(np.searchsorted(C,s,side='right'),len(V)-1)
    return V[idx]
def P(x):
    n=len(x)
    if n<2: return np.zeros(0)
    seq=np.empty(n); seq[0::2]=x[::-1][:(n+1)//2]; seq[1::2]=x[:n//2]; return seq[:-1]*seq[1:]
def vmargin(kU,kT,q):
    NU=int(kU*q); NT=int((1-kT)*q)
    L=np.concatenate([3*q*P(vec(Uv,Uc,NU,q)), 2*q*P(vec(Tv,Tc,NT,q))])
    L.sort(); i=np.arange(1,len(L)+1)
    return float(np.min(L-i))/q
for q in (59269, 200000, 1000000):
    out=[]
    for kU in (0.0,0.1,0.23,0.5,0.8):
        for dT in (0,0.005):
            kT=kU+dT
            m=margin(Fr(kU).limit_denominator(1000),Fr(kT).limit_denominator(1000))
            out.append((kU,dT,round(vmargin(kU,kT,q),4),round(float(m[0]),4)))
    print("q=",q,"(kU,dT,vertex-level margin, continuum margin):",out)
