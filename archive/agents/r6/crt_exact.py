#!/usr/bin/env python3
"""R6: exact (Fraction) CRT constant.  For the up-closed families used by the certification,
count of units x<=n with sig(x) in F equals sum_T c_T N_T,  c_T = sum_{S in F, S subset T} (-1)^{|T-S|},
N_T = #{units <= n divisible by prod T} = n/(3 P_T) + theta_T, |theta_T|<=2/3 ; for T-elements N_T = n/(6 P_T)+theta, |theta|<=1/2.
Reports C_rho = max over thresholds of the rho_31-families {S: rho_S<=y} (incl. empty/full), and
C_v = max over the families {S: v(S)<=y}, v=max(1/2,(1-eta)rho_S) actually used (subset of the former)."""
import itertools, sys
from fractions import Fraction as Fr
P0=int(sys.argv[1]) if len(sys.argv)>1 else 31
eta=Fr(1,10)
PR=[p for p in range(5,P0+1) if all(p%d for d in range(2,p))]
K=len(PR)
rho=[]
for m in range(1<<K):
    r=Fr(1)
    for i in range(K):
        if m>>i&1: r*=Fr(PR[i]-1,PR[i])
    rho.append(r)
def mobius_abs(f):
    c=list(f)
    for i in range(K):
        b=1<<i
        for m in range(1<<K):
            if m&b: c[m]-=c[m^b]
    return sum(abs(x) for x in c)
def Cmax(key):
    best=0; arg=None
    for y in sorted(set(key)):
        f=[1 if key[m]<=y else 0 for m in range(1<<K)]
        s=mobius_abs(f)
        if s>best: best,arg=s,y
    return best,arg
Cr,yr=Cmax(rho)
v=[max(Fr(1,2),(1-eta)*rho[m]) for m in range(1<<K)]
Cv,yv=Cmax(v)
print(f"P0={P0} K={K}: C_rho(max over rho-threshold families)={Cr} at y={float(yr):.6f}; C_v(max over families {{v<=y}} used)={Cv} at y={float(yv):.6f}")
print(f"  units: |error| <= (2/3)C -> {float(Fr(2,3)*Cr):.2f} (c_U=ceil={-(-2*Cr//3)});  T: |error| <= C/2 -> {Cr/2} (R5/dossier used C={Cr})")
print(f"  number of distinct rho values {len(set(rho))} of {1<<K} (ties exist: {len(set(rho))<(1<<K)}), distinct v values {len(set(v))}")
