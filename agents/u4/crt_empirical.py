"""U4: empirical check of Lemma C's counting hypothesis on real integers.
For EVERY n <= NMAX and EVERY threshold family F_t (513 families, exact rho order), compare
  #{units x<=n : S(x) in F_t}  with  (n/3) * sum_{S in F_t} d(S)      (units; bound (2/3)*799)
  #{x<=n, x=3 mod 6 : S(x) in F_t} with (n/6) * sum d(S)              (T;     bound 799, really 799/2)
Also: for 50 sample n, verify the exact identity  count - model = sum_T c_T theta_T(n)  in Fractions at the worst family,
and the full cert-family count (cert(x)=max(1/2,0.9 rho_31) or 1/2 on Z1 u Z2) against q*F with the atom."""
import sys, math
import numpy as np
from fractions import Fraction as Fr
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
PR = [5, 7, 11, 13, 17, 19, 23, 29, 31]; K = 9; N = 512
rho = []
for m in range(N):
    r = Fr(1)
    for i, p in enumerate(PR):
        if m >> i & 1: r *= Fr(p - 1, p)
    rho.append(r)
order = sorted(range(N), key=lambda m: rho[m]); rank = np.empty(N, np.int64)
for i, m in enumerate(order): rank[m] = i
def dS(S):
    r = Fr(1)
    for i, p in enumerate(PR): r *= Fr(1, p) if S >> i & 1 else Fr(p - 1, p)
    return r
Dcum = [Fr(0)]
for m in order: Dcum.append(Dcum[-1] + dS(m))       # Dcum[s] = model density of family of size s
x = np.arange(NMAX + 1, dtype=np.int64)
mask = np.zeros(NMAX + 1, np.int64)
for i, p in enumerate(PR): mask[x % p == 0] |= 1 << i
rk = rank[mask]
isU = (x % 2 != 0) & (x % 3 != 0); isU[0] = False
isT = (x % 6 == 3)
nn = x.astype(np.float64)
maxU = 0.0; maxT = 0.0; argU = argT = None; maxUpos = maxUneg = maxTpos = maxTneg = 0.0
for s in range(0, N + 1):
    ind = rk < s
    D = float(Dcum[s])
    cu = np.cumsum(ind & isU); ct = np.cumsum(ind & isT)
    du = cu - nn * D / 3; dt = ct - nn * D / 6
    du[0] = dt[0] = 0
    a, b = du.max(), du.min()
    maxUpos = max(maxUpos, a); maxUneg = min(maxUneg, b)
    a2, b2 = dt.max(), dt.min()
    maxTpos = max(maxTpos, a2); maxTneg = min(maxTneg, b2)
    m1 = np.abs(du).max(); m2 = np.abs(dt).max()
    if m1 > maxU: maxU, argU = m1, (s, int(np.abs(du).argmax()))
    if m2 > maxT: maxT, argT = m2, (s, int(np.abs(dt).argmax()))
print(f"ALL n<= {NMAX}, all 513 families: units max|dev| = {maxU:.4f} (family size {argU[0]}, n={argU[1]}), range [{maxUneg:.3f},{maxUpos:.3f}]  bound (2/3)C = 532.667")
print(f"                                  T     max|dev| = {maxT:.4f} (family size {argT[0]}, n={argT[1]}), range [{maxTneg:.3f},{maxTpos:.3f}]  bound C = 799 (sharp form C/2 = 399.5)")
# 50 sample n: exact identity at the worst family (size 506) and cert-family check with atom
Fset = set(order[:506]); pc = [bin(m).count('1') for m in range(N)]
cT = {}
for T in range(N):
    v = 0; sub = T
    while True:
        if sub in Fset: v += -1 if (pc[T ^ sub] & 1) else 1
        if sub == 0: break
        sub = (sub - 1) & T
    if v: cT[T] = v
PT = {T: math.prod(PR[i] for i in range(K) if T >> i & 1) for T in range(N)}
rng = np.random.default_rng(883)
samples = sorted(set([NMAX, NMAX - 1, 81578, 140317] + rng.integers(1000, NMAX, 46).tolist()))
ok = 0; worst_cert = (1e9, None)
# cert values for units/T (Z1, Z2 empty for n < 1.6e8 resp 3.7e7: verified below by h and rho computation is unnecessary)
VAL = sorted(set(max(Fr(1, 2), Fr(9, 10) * rho[m]) for m in range(N)))
for n in samples:
    q = Fr(n, 6)
    cnt = int(((rk[:n + 1] < 506) & isU[:n + 1]).sum())
    model = Fr(n, 3) * Dcum[506]
    thsum = Fr(0)
    for T, v in cT.items():
        M = n // PT[T]
        units = 2 * (M // 6) + (M % 6 >= 1) + (M % 6 >= 5)
        thsum += v * (units - Fr(n, 3 * PT[T]))
    assert cnt - model == thsum, n
    ok += 1
    # cert family check with atom 533 (eps part 0 here) at every distinct y in VAL
    certU = np.maximum(0.5, 0.9 * np.array([float(r) for r in rho]))[mask[:n + 1]]
    for y in VAL:
        yF = float(y)
        c_act = int(((certU <= yF + 1e-12) & isU[:n + 1]).sum())
        fam = [m for m in range(N) if max(Fr(1, 2), Fr(9, 10) * rho[m]) <= y]
        modelF = 2 * q * sum(dS(m) for m in fam) + 533
        sl = float(modelF - c_act)
        if sl < worst_cert[0]: worst_cert = (sl, (n, float(y)))
print(f"exact identity count-model = sum_T c_T theta_T(n) verified at family 506 for {ok} sample n (incl. 81578, 140317, {NMAX})")
print(f"cert-family hypothesis #{{units: cert<=y}} <= q F_U(y) (atom 533): min slack over 50 n x {len(VAL)} y = {worst_cert[0]:.3f} at {worst_cert[1]}")
