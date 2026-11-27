import sys; sys.argv=[sys.argv[0]]+sys.argv[1:]
from rankin import *
from mpmath import mpf
import math
# fast float proxy for alpha selection (uses same formulas, primes <=2e5 only)
small=[p for p in PR if p<=200000]
def fl(a,pmin):
    return sum(math.log1p(math.expm1(-a*math.log1p(-1/p))/p) for p in small if p>=pmin)
def delta_bound(delta,a):  # log of delta^a Pi(a), Pi over p>=5
    return iv.mpf(a)*iv.log(iv.mpf(delta)) + logPi(a,5)
out=[]
def P(*s):
    print(*s); out.append(" ".join(map(str,s)))
def show(v): return "%.6e"%float(iv.exp(v).b)
# ---- tail
for P0,eta in [(31,0.10),(43,0.08)]:
    pm=P0+1
    a=best_alpha(lambda a: a*math.log(1-eta)+fl(a,pm),0.01,400)
    best=None
    for aa in [a*0.9,a,a*1.1]:
        v=iv.mpf(aa)*iv.log(1-iv.mpf(eta))+logPi(aa,pm)
        P("tail P0=%d eta=%.2f alpha=%.4f  eps_tail <= %s"%(P0,eta,aa,show(v)))
# ---- f(1/2)
a=best_alpha(lambda a: a*math.log(.5)+fl(a,5),1,400)
for aa in [a*0.95,a,a*1.05]:
    v=delta_bound(0.5,aa); P("f(1/2) alpha=%.4f  <= %s"%(aa,show(v)))
# ---- f(delta)<=delta/10 on (0,1/2] with single fixed alpha: delta^(a-1)Pi(a) increasing in delta for a>=1
for aa in [40,70,100]:
    v=iv.mpf(aa-1)*iv.log(iv.mpf(1)/2)+logPi(aa,5)
    P("sup_{delta<=1/2} f-bound/delta with fixed alpha=%d: <= %s (need <=0.1)"%(aa,show(v)))
# table delta rows
for d,al in [(0.8,7),(0.7,14),(0.6,29),(0.55,45),(0.5,70),(0.4,228),(1/3,684)]:
    v=delta_bound(mpf(d),al); P("delta=%.4f alpha=%d bound<= %s"%(d,al,show(v)))
