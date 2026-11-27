#!/usr/bin/env python3
"""Generate lean/Erdos883/AsymBoxCertL.lean (G5): literal SIG/VALS/cumulative tables + proofs.
Input: agents/g5/eval/lit.txt (printed by the compiled exact evaluator `boxeval lit`)."""
import re
from fractions import Fraction as F
L=open('/home/user/erdos883/agents/g5/eval/lit.txt').read().split('\n')
def parse(s): return [(F(int(a),int(b)),F(int(c),int(d))) for a,b,c,d in re.findall(r'\((-?\d+)/(\d+), (-?\d+)/(\d+)\)',s)]
V,C2,C1=parse(L[1]),parse(L[2]),parse(L[3])
assert len(V)==len(C2)==len(C1)==452
ps=[5,7,11,13,17,19,23,29,31]
def tab(ps,h):
    if not ps: return [h(frozenset())]
    return tab(ps[1:],h)+tab(ps[1:],lambda S: h(S|{ps[0]}))
def val(S):
    r=F(1)
    for p in S: r*=1-F(1,p)
    return max(F(1,2),F(9,10)*r)
def dens(S):
    r=F(1)
    for p in ps: r*= F(1,p) if p in S else 1-F(1,p)
    return r
SIG=tab(ps,lambda S:(val(S),dens(S)))
from collections import defaultdict
dd=defaultdict(F)
for v,m in SIG: dd[v]+=m
assert sorted(dd.items())==V
def q(x): return f"q {x.numerator} {x.denominator} (Nat.succ_ne_zero _) rfl"
def lit(t,name,doc):
    rows=[f"({q(a)}, {q(b)})" for a,b in t]
    body=",\n  ".join(", ".join(rows[i:i+3]) for i in range(0,len(rows),3))
    return f"/-- {doc} -/\ndef {name} : List (ℚ × ℚ) := [\n  {body}]\n"
PRE=[];acc=F(0)
for v,m in V: PRE.append((v,acc)); acc+=m
assert acc==1
def tree(t):
    if not t: return ".lf"
    mid=len(t)//2
    k,p=t[mid]
    return f"(.nd ({q(k)}) ({q(p)})\n  {tree(t[:mid])}\n  {tree(t[mid+1:])})"
s=open('/home/user/erdos883/agents/g5/gen/AsymBoxCertL.head.lean').read()
s=s.replace('--LITERALS--', lit(SIG,'SIGlit','`Box.sigPairs` (512 entries, `tab` order).')+"\n"+
  lit(V,'VALSlit','`Box.VALS` (452 strictly increasing values with positive masses).')+"\n"+
  lit(C2,'CUM2lit','`Box.cumL 2 VALSlit 0`.')+"\n"+lit(C1,'CUM1lit','`Box.cumL 1 VALSlit 0`.')+"\n"+
  lit(PRE,'PRElit','`pre VALSlit 0`: values with the mass before them.')+"\n"+
  "/-- Balanced search tree over `PRElit`. -/\ndef TFlit : QTree :=\n  "+tree(PRE)+"\n")
open('/home/user/erdos883/lean/Erdos883/AsymBoxCertL.lean','w').write(s)
print(len(s))
