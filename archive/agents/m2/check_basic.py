"""Sanity checks for Lemmas 2.1 (parity), 4.1 (Gap Lemma), 5.1 (Ladder), 5.2 (power-owned rungs),
and Theorem 6.1 (k=1 explicit cycle).  Run: python3 -I check_basic.py"""
from math import gcd
import itertools, random

def f(n): return n//2 + n//3 - n//6
def is_pp(v):  # 1 or a prime power
    if v == 1: return True
    p = next(p for p in range(2, v+1) if v % p == 0)
    while v % p == 0: v //= p
    return v == 1

# Lemma 2.1: in G(A) evens are independent; T-T non-adjacent (both divisible by 3)
for x, y in itertools.combinations(range(1, 400), 2):
    if x % 2 == 0 and y % 2 == 0: assert gcd(x, y) > 1
    if x % 6 == 3 and y % 6 == 3: assert gcd(x, y) > 1
print('parity facts ok')

# Gap Lemma: x odd, d even, d-1 prime power => x+1 or x+d-1 coprime to x(x+d)
cnt = 0
for d in range(2, 200, 2):
    if not is_pp(d-1): continue
    for x in range(1, 20001, 2):
        y = x + d
        assert gcd(x+1, x*y) == 1 or gcd(x+d-1, x*y) == 1, (x, d)
        cnt += 1
print('gap lemma ok on', cnt, 'pairs; d<=14 all covered:', all(is_pp(d-1) for d in range(2, 16, 2)))
x, y = 12815, 12831
assert all(gcd(e, x*y) > 1 for e in range(x+1, y, 2))
print('bad 16-gap', (x, y), x, '=5*11*233;', y, '=3*7*13*47')

# Ladder Lemma: tau = 3 mod 6: tau+1 or tau+5 coprime to tau(tau+6); classification mod 30
for tau in range(3, 10**6, 6):
    g1 = gcd(tau+1, tau*(tau+6)) == 1; g5 = gcd(tau+5, tau*(tau+6)) == 1
    assert g1 or g5
    assert g1 == (tau % 30 != 9) and g5 == (tau % 30 != 15), tau
print('ladder lemma ok; fragile rungs exactly tau = 9, 15 mod 30')

# power-owned rungs: rung (tau,tau+6) whose good candidates are all powers of 2
own = []
for c in range(2, 62):
    e = 1 << c
    for tau in (e-1, e-5):
        if tau >= 3 and tau % 6 == 3:
            good = [z for z in (tau+1, tau+5) if gcd(z, tau*(tau+6)) == 1]
            if good and all(z & (z-1) == 0 for z in good): own.append((tau, c))
assert all(c % 4 == 0 or tau == 3 for tau, c in own), own
print('power-owned rungs:', own[:6], '... (tau=3 or c = 0 mod 4)')

# Theorem 6.1 (k=1): y - 3 - c1 - 9 - ... - tau_m - 2 - y
def ladder_conn(tau):
    return tau+1 if gcd(tau+1, tau+6) == 1 else tau+5
tot = 0
for n in range(6, 301):
    A0 = [x for x in range(1, n+1) if gcd(x, 6) > 1]
    for u in (x for x in range(1, n+1) if gcd(x, 6) == 1):
        A = set(A0) | {u}
        for m in range(1, n//6 + 1):
            cyc = [u, 3]
            for i in range(1, m):
                tau = 6*i - 3; cyc += [ladder_conn(tau), tau+6]
            cyc.append(2)
            L = len(cyc); assert L == 2*m+1 and len(set(cyc)) == L and set(cyc) <= A
            assert all(gcd(cyc[i], cyc[(i+1) % L]) == 1 for i in range(L))
            tot += 1
print('Theorem 6.1 cycles verified:', tot)
