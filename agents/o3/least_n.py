#!/usr/bin/env python3
# O3: least n for which R5-strip inequality (3.1') + defect existence hold, for all n' >= n (monotone in each e-interval).
import sys
from strip_o3 import ineq, e_of, W2, Wn
from fractions import Fraction as Fr
for n in (33648,33649,82558,187890,187891,1113958,1113959,1616614,1616615,7159294,7159295):
    print("n",n,"W2",W2(n),"W",Wn(n),"e",e_of(n),"e/q",float(Fr(6*e_of(n),n)))
def ok(n): return ineq(n,verbose=False)[0]
lo,hi=int(sys.argv[1]),int(sys.argv[2])   # assume ok(hi), not ok(lo), same e on [lo,hi]
assert e_of(lo)==e_of(hi), (e_of(lo),e_of(hi))
print("ok(lo)",ok(lo),"ok(hi)",ok(hi))
while hi-lo>1:
    mid=(lo+hi)//2
    if ok(mid): hi=mid
    else: lo=mid
    print(lo,hi,flush=True)
print("least n in interval:",hi); ineq(lo); ineq(hi)
