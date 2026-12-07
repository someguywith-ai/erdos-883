#!/usr/bin/env python3
"""O3: numerical/interval checks of every inequality of the Z2 lemma (PROOFS.md Part B) at n = P7, 4e7, 1e9, 1e12,
plus the analytic all-n step (T*).  Interval arithmetic: mpmath.iv (upper/lower endpoints used in the safe direction)."""
from mpmath import iv, mp
from fractions import Fraction as Fr
import math
iv.dps=40; mp.dps=40
beta=iv.mpf('1.46e-6')      # >= B(1/2,70)=1.455455e-6 (T2b)
eps2=iv.mpf('1.4513e-6')    # >= f(1/2) (T2b)
tau=iv.mpf('3.5e-5')        # Theta budget used in (*) of R6/S2
q0=Fr(82558,6)
PR=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]
def W(n):
    p=1;w=0
    for x in PR:
        if p*x<=n: p*=x; w+=1
        else: break
    return w
def W2(n):
    best=0
    def rec(i,pa,pb,c):
        nonlocal best
        best=max(best,c)
        if i==len(PR): return
        p=PR[i]
        if pa*p<=n: rec(i+1,pa*p,pb,c+1)
        if pb*p<=n: rec(i+1,pa,pb*p,c+1)
    rec(0,1,1,0); return best
def rho_min(n):
    r=Fr(1)
    for x in PR[:W(n)]: r*=Fr(x-1,x)
    return r
def lo(x): return x.a
def hi(x): return x.b
def check(n):
    q=iv.mpf(n)/6; e=min(2**W2(n),4**W(n))
    d0=iv.mpf(1)/2*(2*iv.mpf(n)*beta)**(iv.mpf(-1)/70)
    print(f"\n=== n = {n:.6g}  q = {float(q.a):.6g}  W = {W(n)}  W2 = {W2(n)}  e = {e}")
    print(f"  delta_0 (Rankin floor for every rho in L) = {float(d0.a):.6f};  actual min rho over x<=n = rho(P_W) = {float(rho_min(n)):.6f}")
    Tstar=1.9997*q*d0**2/e
    print(f"  (T*) ratio 1.9997 q delta0^2 / e = {float(Tstar.a):.4g}  (need >= 1)   e/q = {float((e/q).b):.3g} (need <= 0.1)")
    c12=12*q*eps2
    print(f"  c(1/2) <= 2 eps2 n = {float(c12.b):.2f};  |Theta| <= 24 eps2 q = {float((2*c12).b):.2f};  when a Z2 vertex is kept: D < c(1/2)")
    # Prop 2.4: ell(s) >= 24 q B(s) on (delta0,1/2]: min over log grid of [ell(s)-24 q beta (2s)^70]/(q s^2)
    worst=None
    N=4000
    for i in range(N+1):
        s=d0*(iv.mpf(1)/2/d0)**(iv.mpf(i)/N)
        val=(2*q*s**2-12*q*beta*(2*s)**70-e-24*q*beta*(2*s)**70)/(q*s**2)
        if worst is None or val.a<worst[0]: worst=(val.a,float(s.a))
    print(f"  Prop 2.4: min_s [ell(s)-24 q B(s,70)]/(q s^2) over {N+1} log-grid pts = {float(worst[0]):.6f} at s={worst[1]:.4f} (analytic bound: 2-144beta-e/(q d0^2) = {float((2-144*beta-e/(q*d0**2)).a):.6f})")
    # ell increasing: ell'(s)/(q s) >= 4 - 3360 beta
    print(f"  ell'(s)/(q s) >= 4-3360 beta = {float((4-3360*beta).a):.6f} > 0")
    # case v >= ell(1/2): ell(1/2) >= |Theta|
    l12=q/2-12*q*beta-e
    print(f"  ell(1/2) - 24 eps2 q = {float((l12-2*c12).a):.4g} >= 0")
    # S7 (all kept units in Z2): count >= q rho* - 2k - e/2 - 1/3 with k <= 6 q beta (2 rho*)^70 ; min over rho* in [d0,1/2)
    worst=None
    for i in range(N+1):
        r=d0*(iv.mpf(1)/2/d0)**(iv.mpf(i)/N)
        cnt=q*r-12*q*beta*(2*r)**70-iv.mpf(e)/2-iv.mpf(1)/3
        v=cnt/(q*r)
        if worst is None or v.a<worst[0]: worst=(v.a,float(r.a),float(cnt.a))
    print(f"  S7: min over rho* of (#coprime T in T_A')/(q rho*) >= {float(worst[0]):.6f} (rho*={worst[1]:.4f}, count >= {worst[2]:.4g})")
    # bulk defect partner after discards (x=1/2 option): q*34/q0 - (2^W(n)+2) - c(1/2) > 0
    sur=q*34/iv.mpf(q0.numerator)*q0.denominator
    print(f"  bulk defect partner (x=1/2 option, after <= c(1/2) discards): q*34/q0 - 2^W - 2 - c(1/2) = {float((sur-2**W(n)-2-c12).a):.6g} > 0")
    # combination: Delta_b >= 2c(1/2)+1 from (*):  tau q - 24 eps2 q - 1
    print(f"  bulk combination: (tau - 24 eps2) q - 1 = {float(((tau-24*eps2)*q-1).a):.4g} >= 0")
    # inserted Z2-extras: I_Z = 0.2 q - e >= s + tau_Theta with s <= c(1/2)+1
    print(f"  extras: 0.2q - e - (c(1/2)+1) - 24 eps2 q = {float((q/5-e-c12-1-2*c12).a):.6g} > 0")
    # S1 inequality (kappa<0.05) for n>=P7: (M - g - 1/10 - 3.5e-5) q >= 518 + 4^W with M=26/55 (S1 at 140,317, q-monotone)
    M=iv.mpf(26)/55
    print(f"  S1 (S1'): (26/55 - 1/200 - 1/10 - 3.5e-5) q - 518 - 4^W = {float(((M-iv.mpf(1)/200-iv.mpf(1)/10-tau)*q-518-4**W(n)).a):.6g} > 0")
    # strip (Part A) at this n with M_s(q0)=863/3025 lower bound
    Ms=iv.mpf(863)/3025
    print(f"  strip (3.1a): (M_s(q0) - 1/20 - 1/100 - tau) q - 906 - e - 13 = {float(((Ms-iv.mpf(1)/20-iv.mpf(1)/100-tau)*q-906-e-13).a):.6g} > 0")
for n in (37182145,40000000,10**9,10**12):
    check(n)
# analytic (T*) for all n >= P7: e <= 4^W <= 4 (n/5)^(ln4/ln7);  1.9997 q d0^2 = (1.9997/24) (2 beta)^(-1/35) n^(34/35)
a=iv.log(4)/iv.log(7)
for n in (37182145,10**8,10**12,10**20,10**50,10**100):
    N=iv.mpf(n)
    r=(iv.mpf('1.9997')/24*(2*beta)**(iv.mpf(-1)/35)*N**(iv.mpf(34)/35))/(4*(N/5)**a)
    print(f"analytic (T*) ratio at n={n:.3g}: {float(r.a):.4g}")
print("exponent 34/35 - ln4/ln7 =",float((iv.mpf(34)/35-a).a))
