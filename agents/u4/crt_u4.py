"""U4: independent recomputation of C = max_y sum_T |c_T| (P = primes 5..31), exact rationals, by a DIFFERENT algorithm:
incremental Moebius coefficients. Families F_t = {S : rho(S) <= t} form a chain; adding one signature S0 to F changes
c_T = sum_{S subset T, S in F} (-1)^{|T|-|S|} by (-1)^{|T \\ S0|} for every T superset of S0 (and nothing else).
Cross-check: direct submask enumeration of c_T at several families; the clipped-cert family check; the theta ranges."""
from fractions import Fraction as Fr
from itertools import combinations
PR = [5, 7, 11, 13, 17, 19, 23, 29, 31]; K = len(PR); N = 1 << K
rho = []
for m in range(N):
    r = Fr(1)
    for i, p in enumerate(PR):
        if m >> i & 1: r *= Fr(p - 1, p)
    rho.append(r)
assert len(set(rho)) == N, "ties"
order = sorted(range(N), key=lambda m: rho[m])
pc = [bin(m).count('1') for m in range(N)]
c = [0] * N; best = 0; best_at = None; tot = 0; hist = []
for idx, S0 in enumerate(order):
    # add S0
    comp = (N - 1) ^ S0
    sub = comp
    while True:
        T = S0 | sub
        old = c[T]; c[T] += -1 if (pc[sub] & 1) else 1
        tot += abs(c[T]) - abs(old)
        if sub == 0: break
        sub = (sub - 1) & comp
    hist.append(tot)
    if tot > best: best, best_at = tot, (idx + 1, rho[S0])
print(f"incremental: max_t sum_T|c_T| = {best} at family size {best_at[0]} (threshold rho={float(best_at[1]):.6f})")
# direct check of a few families by submask enumeration
def direct(Fset):
    s = 0
    for T in range(N):
        v = 0; sub = T
        while True:
            if sub in Fset: v += -1 if (pc[T ^ sub] & 1) else 1
            if sub == 0: break
            sub = (sub - 1) & T
        s += abs(v)
    return s
for size in [0, 1, 50, 128, 256, best_at[0], 400, 511, 512]:
    Fset = set(order[:size]); d = direct(Fset)
    assert d == (hist[size - 1] if size else 0), (size, d)
print("direct submask enumeration agrees at 9 family sizes")
# relevant (clipped) families: cert<=y with y>=1/2  <=> rho <= y/0.9 ; thresholds t >= 5/9
rel = [hist[i] for i in range(N) if rho[order[i]] >= Fr(5, 9)]
print(f"max over families with threshold >= 5/9 (the ones cert<=y, y>=1/2 can produce): {max(rel)}; min rho_31 = {float(rho[N-1]):.5f}")
# theta ranges: units count in [1,M] = M/3 + theta(M) ; T count floor((M+3)/6)
import math
P = math.prod(PR)
th_u = set(); th_t = set()
for Mm in range(0, 6):
    th_u.add(Fr(Mm // 6 * 2 + (Mm % 6 >= 1) + (Mm % 6 >= 5)) - Fr(Mm, 3))
    th_t.add(Fr((Mm + 3) // 6) - Fr(Mm, 6))
print("units: units([1,M]) - M/3 over M mod 6:", sorted(th_u), " => with frac(n/P_T)/3 in [0,1/3): theta_U in (-2/3, 2/3]")
print("T    : #T([1,M])  - M/6 over M mod 6:", sorted(th_t), " => with frac/6 in [0,1/6): theta_T in (-1/2, 1/2]")
print("so |error| <= (2/3)*C = %.3f (units), (1/2)*C = %.1f (T); manuscript uses c_U=533, c_T=799 (conservative)" % (2 * best / 3, best / 2))
# main term identity check: sum_T c_T/P_T == sum_{S in F} d(S) at best family
Fset = set(order[:best_at[0]])
def dS(S):
    r = Fr(1)
    for i, p in enumerate(PR): r *= Fr(1, p) if S >> i & 1 else Fr(p - 1, p)
    return r
cc = {}
for T in range(N):
    v = 0; sub = T
    while True:
        if sub in Fset: v += -1 if (pc[T ^ sub] & 1) else 1
        if sub == 0: break
        sub = (sub - 1) & T
    cc[T] = v
lhs = sum(Fr(cc[T], math.prod(PR[i] for i in range(K) if T >> i & 1)) for T in range(N))
rhs = sum(dS(S) for S in Fset)
print("main-term identity sum_T c_T/P_T == sum_{S in F} d(S):", lhs == rhs)
