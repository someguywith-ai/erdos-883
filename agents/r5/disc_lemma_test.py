import numpy as np, sys
sys.argv=[sys.argv[0]]
from strip_exact import UV,UC,TV,TC,pieces
from fractions import Fraction as Fr
from disc_check import vec,P,Uv,Uc,Tv,Tc
import bisect
def test(kU,kT,q):
    L=sorted((float(a),float(b)) for a,b in pieces(UV,UC,Fr(kU).limit_denominator(2000),3)+pieces(TV,TC,1-Fr(kT).limit_denominator(2000),2))
    vals=np.array([a for a,_ in L]); cum=np.cumsum([b for _,b in L])
    NU=int(kU*q); NT=int((1-kT)*q)
    vert=np.sort(np.concatenate([3*P(vec(Uv,Uc,NU,q)),2*P(vec(Tv,Tc,NT,q))]))   # q-units LB
    # N_disc(w)=#{vert<=w}; compare with q*Mass(w)
    worst=-1e9
    idx=np.searchsorted(vals,vert*(1+1e-12),side="right")   # number of pieces with LB<=w
    mass=np.where(idx>0,cum[np.maximum(idx-1,0)],0.0)
    nd=np.searchsorted(vert,vert,side='right')
    return float((nd-q*mass).max())
J=len(set(UV))-1+len(set(TV))-1+4
print("proved bound J_U+J_T+4 =",J)
for q in (59269,300000):
    for kU,kT in [(0.23,0.23),(0.1,0.105),(0.5,0.5),(0.9,0.9),(0.0,0.0),(0.3,0.305)]:
        print(q,kU,kT,"max(N_disc - q*Mass) =",round(test(kU,kT,q),2))
