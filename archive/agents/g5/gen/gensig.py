from fractions import Fraction as F
ps=[5,7,11,13,17,19,23,29,31]
def tab(ps,h):
    if not ps: return [h(frozenset())]
    p,r=ps[0],ps[1:]
    return tab(r,h)+tab(r,lambda S: h(S|{p}))
def val(S):
    r=F(1)
    for p in S: r*=1-F(1,p)
    return max(F(1,2),F(9,10)*r)
def dens(S):
    r=F(1)
    for p in ps: r*= F(1,p) if p in S else 1-F(1,p)
    return r
sig=tab(ps,lambda S:(val(S),dens(S)))
def q(x): return f"q {x.numerator} {x.denominator} (Nat.succ_ne_zero _) rfl"
rows=[f"({q(v)}, {q(m)})" for v,m in sig]
body=",\n  ".join(", ".join(rows[i:i+4]) for i in range(0,len(rows),4))
open('/tmp/claude-0/g5/sig.lean.part','w').write("def SIGlit : List (ℚ × ℚ) := [\n  "+body+"]\n")
# cross-check VALS
import re
L=open('/home/user/erdos883/agents/g5/eval/lit.txt').read().split('\n')
V=[(F(int(a),int(b)),F(int(c),int(d))) for a,b,c,d in re.findall(r'\((-?\d+)/(\d+), (-?\d+)/(\d+)\)',L[1])]
from collections import defaultdict
dd=defaultdict(F)
for v,m in sig: dd[v]+=m
print(sorted(dd.items())==V)
