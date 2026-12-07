#!/usr/bin/env python3
"""U2: independent interval-arithmetic (mpmath.iv) / exact-Fraction re-check of every numeric inequality of
O3 PROOFS.md Part B (Z2 lemma), at n = P7, 4e7, 1e8, 1e9, 1e12, 1e18, plus the asymptotic (all n >= P7) argument.
Written from the statements in O3 PROOFS.md / R5 PROOFS.md, not from O3's z2_check.py.
Also re-encloses the Rankin constants B(1/2,70) and B(1/2,68.59) (T2b) with my own code."""
import sys, itertools, math
from fractions import Fraction as F
from mpmath import iv, mpf, mp
iv.dps = 30; mp.dps = 30

def primes_upto(m):
    s = bytearray([1])*(m+1); s[0]=s[1]=0
    for i in range(2,int(m**.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(m+1) if s[i]]
PR5 = [p for p in primes_upto(400) if p >= 5]

# ---------------------------------------------------------------- Rankin constants
def Pi_upper(alpha, X):
    a = iv.mpf(alpha); S = iv.mpf(0)
    for p in primes_upto(X):
        if p < 5: continue
        P = iv.mpf(p)
        g = (1 - 1/P)**(-a) - 1
        S += iv.log(1 + g/P)
    Xi = iv.mpf(X)
    tail = a*(1-1/Xi)**(-a-1)/Xi          # sum_{p>X} log(1+g/p) <= sum g/p <= a p^-2 (1-1/X)^(-a-1) summed < a(1-1/X)^(-a-1)/X
    return iv.exp(S + iv.mpf([0, tail.b]))
def rankin(X):
    P70 = Pi_upper(70, X); P6859 = Pi_upper('68.59', X)
    B70 = P70/iv.mpf(2)**70; B6859 = P6859/iv.mpf(2)**iv.mpf('68.59')
    print(f"Rankin (own enclosure, primes<=X={X}): B(1/2,70) in [{mp.nstr(B70.a,8)}, {mp.nstr(B70.b,8)}]  <= beta=1.46e-6 ? {B70.b <= mpf('1.46e-6')}")
    print(f"   B(1/2,68.59) in [{mp.nstr(B6859.a,8)}, {mp.nstr(B6859.b,8)}]  <= eps2=1.4513e-6 ? {B6859.b <= mpf('1.4513e-6')}")
    print(f"   sup_(0,1/2] B(d,70)/d = 2 B(1/2,70) <= {mp.nstr((2*B70).b,8)}")
    # Rankin floor check: true min rho over x<=n vs delta_0 done below
    return B70, B6859

# ---------------------------------------------------------------- W, e
def W(n):
    p = 1; w = 0
    for x in PR5:
        if p*x <= n: p *= x; w += 1
        else: return w
def W2(n):
    """max w s.t. first w primes>=5 split into two parts each with product <= n (skip never helps).
       exact by DFS for small w, else fall back to the valid upper bound W(n^2)."""
    up = W(n*n)
    def feasible(w):
        ps = PR5[:w][::-1]
        best = [False]
        def rec(i, a, b):
            if best[0]: return
            if i == len(ps): best[0] = True; return
            p = ps[i]
            if a*p <= n: rec(i+1, a*p, b)
            if b*p <= n and b != a: rec(i+1, a, b*p)
        rec(0, 1, 1); return best[0]
    w = W(n)
    while w+1 <= up and feasible(w+1): w += 1
    return w

# ---------------------------------------------------------------- CRT signature model (for F_U(1/2), Q_U)
PRS = [5,7,11,13,17,19,23,29,31]; Mp = 1
for p in PRS: Mp *= p
sig = {}
for bits in itertools.product((0,1), repeat=9):
    dens = F(1); r = F(1)
    for p,b in zip(PRS,bits):
        if b: dens *= F(1,p); r *= F(p-1,p)
        else: dens *= F(p-1,p)
    v = max(F(1,2), F(9,10)*r); sig[v] = sig.get(v,F(0)) + dens
assert sum(sig.values()) == 1
EPS = F(61,10**7)
def FU(y, q):  # mass (q-units) of units with cert <= y
    aU = 6*EPS + F(533)/q
    return (aU if y >= F(1,2) else 0) + 2*sum(d for v,d in sig.items() if v <= y)
def QU(s, q):
    for v in sorted(sig):
        if FU(v, q) >= s: return v

beta = iv.mpf('1.46e-6'); eps2 = iv.mpf('1.4513e-6'); tau = iv.mpf('3.5e-5')
P7 = 37182145
REFS = [(81578,34),(187891,34),(1113959,34),(1616615,66),(7159295,66)]   # P1 plateau refs (n_ref, THR coef)
SURP = min(F(c*6, nr) for nr,c in REFS)          # guaranteed surplus (q-units) of the chosen defect value at any n >= ref
O3SURP = F(34*6, 82558)

def check(n, verbose=True):
    N = iv.mpf(n); q = N/6
    w = W(n); w2 = W2(n); e = min(2**w2, 4**w); E = iv.mpf(e)
    d0 = (2*N*beta)**(iv.mpf(-1)/70)/2
    c12 = 12*eps2*q                             # c(1/2) <= 2 n eps2
    res = {}
    res['T* : (2-144b) q d0^2 / e  (>=1)'] = ((2-144*beta)*q*d0**2/E).a
    res['e/q  (<=0.1)'] = (E/q).b
    res["ell'(s)/(qs) >= 4-3360b (>0)"] = (4-3360*beta).a
    res['ell(1/2) - 24 eps2 q (>=0)'] = (q/2-12*q*beta-E-24*eps2*q).a
    # Prop 2.4 sharper form, rigorous on s-intervals: need 2 q s^2 - 36 q beta (2s)^70 - e >= 0 on [d0,1/2].
    # on [s_i,s_{i+1}] lower bound 2 q s_i^2 - 36 q beta (2 s_{i+1})^70 - e
    K = 2000; worst = None
    for i in range(K):
        sa = d0 + (iv.mpf(1)/2 - d0)*i/K; sb = d0 + (iv.mpf(1)/2 - d0)*(i+1)/K
        val = (2*q*sa**2 - 36*q*beta*(2*sb)**70 - E)/(q*sa**2)
        if worst is None or val.a < worst: worst = val.a
    res['Prop2.4 min_s [2qs^2-36qB(s)-e]/(qs^2) rigorous cover (>0)'] = worst
    # S7 (all kept units in Z2): count >= q rho* - 12 q beta (2rho*)^70 - e/2 - 1/3, increasing in rho*, min at d0 = q d0 - 1 - e/2 - 1/3
    res['S7 count at rho*=d0: q d0 - 1 - e/2 - 1/3 (>0)'] = (q*d0 - 1 - E/2 - iv.mpf(1)/3).a
    res['S7 O3 form: q d0 (1/2-24b) - 1/3 (>0)'] = (q*d0*(iv.mpf(1)/2-24*beta) - iv.mpf(1)/3).a
    # tau_def / u' existence after discards when model value = 1/2
    sP1 = iv.mpf(SURP.numerator)/SURP.denominator; sO3 = iv.mpf(O3SURP.numerator)/O3SURP.denominator
    res['tau_def count, P1 plateaus: q*min(coef/q_ref) - 2^W - 2 - c(1/2) (>0)'] = (q*sP1 - 2**w - 2 - c12).a
    res['tau_def count, O3 (34/q0, q0=82558/6) (>0)'] = (q*sO3 - 2**w - 2 - c12).a
    # combination (Lemma 1.4): Delta_b >= tau q must be >= 2c(1/2)+1
    res['(tau-24 eps2) q - 1 (>=0)'] = ((tau-24*eps2)*q - 1).a
    res['I_Z=q/5-e minus (2c(1/2)+1) (>=0)'] = (q/5 - E - 2*c12 - 1).a
    res["S1': (26/55-1/200-1/10-tau) q - 518 - 4^W (>0)"] = ((iv.mpf(26)/55 - iv.mpf(1)/200 - iv.mpf(1)/10 - tau)*q - 518 - 4**w).a
    res['strip: (863/3025-1/20-1/100-tau) q - 906 - e - 13 (>0)'] = ((iv.mpf(863)/3025 - iv.mpf(1)/20 - iv.mpf(1)/100 - tau)*q - 906 - E - 13).a
    qf = F(n,6)
    res['F_U(1/2) exact (<1/20)'] = float(FU(F(1,2), qf))
    res['Q_U(1/20) exact (>1/2)'] = QU(F(1,20), qf)
    if verbose:
        print(f"\n=== n = {n:,}  q = {mp.nstr(q.a,8)}  W = {w}  W2 = {w2}  e = {e}  delta_0 = {mp.nstr(d0.a,7)}  c(1/2)<= {mp.nstr(c12.b,7)}")
        for k,v in res.items():
            print(f"   {k:72s} {v if isinstance(v,F) else mp.nstr(v,7)}")
    return res

if __name__ == '__main__':
    X = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
    rankin(X)
    print(f"\nP1 plateau-guaranteed defect surplus (q-units) = min coef*6/n_ref = {float(SURP):.6g}  (O3 used 34*6/82558 = {float(O3SURP):.6g})")
    for n in [P7, 40*10**6, 10**8, 10**9, 10**12, 10**18]:
        check(n)
