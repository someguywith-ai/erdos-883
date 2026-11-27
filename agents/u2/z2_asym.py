#!/usr/bin/env python3
"""U2: all-n (n >= P7) argument for the Z2 inequalities, by W-plateaus.
On [P_w, P_{w+1}) the RHS terms 2^W, 4^W (>= e(n)) are constant and every LHS (multiple of q, q*d0^2 ~ n^(34/35),
q*d0 ~ n^(69/70)) is increasing in n, so each inequality on the plateau follows from its value at n = P_w.
We check w = 7..40 explicitly in mpmath.iv with e := 4^W (upper bound), and then observe that from P_w to P_{w+1}
every LHS grows by a factor >= p_{w+1}^(34/35) >= 26 while every RHS grows by a factor <= 4, so the ratio LHS/RHS
increases with w; the explicit list is therefore only a confirmation."""
from mpmath import iv, mp
iv.dps = 40; mp.dps = 20
def primes_upto(m):
    s = bytearray([1])*(m+1); s[0]=s[1]=0
    for i in range(2,int(m**.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(5,m+1) if s[i]]
PS = primes_upto(1000)
beta = iv.mpf('1.46e-6'); eps2 = iv.mpf('1.4513e-6'); tau = iv.mpf('3.5e-5')
SURP = iv.mpf(66*6)/7159295
P = 1
worst = {}
for w in range(1, 41):
    P *= PS[w-1]
    if w < 7: continue
    N = iv.mpf(P); q = N/6; E = iv.mpf(4)**w; T2 = iv.mpf(2)**w
    d0 = (2*N*beta)**(iv.mpf(-1)/70)/2; c12 = 12*eps2*q
    r = {
      'T*  (2-144b)q d0^2 / 4^W': ((2-144*beta)*q*d0**2/E).a,
      'ell(1/2)/(24 eps2 q)': ((q/2-12*q*beta-E)/(24*eps2*q)).a,
      'S7  (q d0 - 4/3)/(e/2)': ((q*d0-iv.mpf(4)/3)/(E/2)).a,
      'tau_def (P1) q(SURP-12eps2)/(2^W+2)': (q*(SURP-12*eps2)/(T2+2)).a,
      'comb (tau-24eps2)q / 1': ((tau-24*eps2)*q).a,
      'I_Z (q/5-24eps2 q)/(4^W+1)': ((q/5-24*eps2*q)/(E+1)).a,
      "S1' (26/55-.105-tau)q/(518+4^W)": (((iv.mpf(26)/55-iv.mpf(21)/200-tau)*q)/(518+E)).a,
    }
    for k,v in r.items():
        if k not in worst or v < worst[k][0]: worst[k] = (v, w)
    if w in (7,8,9,10,12,15,20,30,40):
        print(f"w={w:2d} P_w={mp.nstr(N.a,6):>10}  d0={mp.nstr(d0.a,5)}  " + "  ".join(f"{k.split()[0]}={mp.nstr(v,4)}" for k,v in r.items()))
print("\nminimum ratio over w=7..40 (all must be >= 1):")
for k,(v,w) in worst.items(): print(f"  {k:40s} {mp.nstr(v,6):>12}  at w={w}")
# growth factors
print("\nmin LHS growth factor p_{w+1}^(34/35) for w>=7:", mp.nstr((iv.mpf(PS[7])**(iv.mpf(34)/35)).a,5), "  RHS growth <= 4")
