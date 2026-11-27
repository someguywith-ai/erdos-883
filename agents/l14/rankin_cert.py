# Compute (exactly, integer arithmetic) the rounded products used by AsymRankinNum.lean,
# mirroring Lean's `cand` and `rprod`, and the resulting certified constants.
import sys
from fractions import Fraction as F
def cand(D,lo,X): return [k for k in range(lo,X+1) if all(not (k%d==0) or d==k for d in D)]
def rprod(alpha,ks,u):
    for k in ks:
        num=k*(k-1)**alpha+k**alpha-(k-1)**alpha; den=k*(k-1)**alpha
        u=(u*num+den-1)//den
    return u
def smallprimes(n): return [p for p in range(2,n+1) if all(p%q for q in range(2,int(p**.5)+1))]
for (alpha,lo,X,delta,name) in [(int(a),int(l),int(x),F(d),nm) for a,l,x,d,nm in [s.split(':') for s in sys.argv[1:]]]:
    D=smallprimes(int(X**.5)+1); K=64
    ks=cand(D,lo,X); r=rprod(alpha,ks,2**K)
    tail=1/(1-F(alpha,X-alpha))
    c=delta**alpha*F(r,2**K)*tail
    print(name,'alpha',alpha,'lo',lo,'X',X,'#cand',len(ks),'D',D[-1],'rprod',r,'const',float(c))
