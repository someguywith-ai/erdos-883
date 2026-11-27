"""Theorem E (Pi-tolerant monotone chain) -- explicit cycle construction + verification.
Run: python3 -I thmE.py   (self-test on random sets, small-k theorem check, n=17220 example)"""
import random, sys, bisect
from math import gcd

def f(n): return n//2 + n//3 - n//6
def is_pow2(e): return e > 0 and e & (e-1) == 0

def verify_cycle(A, cyc, L):
    Aset = set(A)
    assert len(cyc) == L, (len(cyc), L)
    assert len(set(cyc)) == L, 'repeated vertex'
    assert all(v in Aset for v in cyc), 'vertex not in A'
    for i in range(L):
        assert gcd(cyc[i], cyc[(i+1) % L]) == 1, ('non-edge', cyc[i], cyc[(i+1) % L])
    return True

def setup(n, A, y=None):
    odds = sorted(x for x in A if x % 2)
    evs = sorted(x for x in A if x % 2 == 0)
    units = [x for x in odds if x % 3]
    if y is None:
        y = 1 if 1 in A else None
        if y is None:   # choose unit minimising t
            best = None
            for u in units:
                Op = [x for x in odds if x != u]
                t = next(i for i, x in enumerate(Op) if gcd(x, u) == 1) if any(gcd(x, u) == 1 for x in Op) else len(Op)
                if best is None or t < best[0]: best = (t, u)
            y = best[1]
    Op = [x for x in odds if x != y]
    t = 0
    while t < len(Op) and gcd(Op[t], y) != 1: t += 1
    Z, S = Op[:t], Op[t:]
    Pi = [e for e in evs if is_pow2(e)]
    # local non-power candidate for each consecutive gap of S
    loc = []
    for i in range(len(S) - 1):
        a, b = S[i], S[i+1]
        lo = bisect.bisect_right(evs, a); hi = bisect.bisect_left(evs, b)
        c = next((e for e in evs[lo:hi] if not is_pow2(e) and gcd(e, a*b) == 1), None)
        loc.append(c)
    return y, Z, S, Pi, loc

def build(n, A, m, data):
    """C_{2m+1} via Theorem E, or None if the power-of-2 supply is insufficient."""
    y, Z, S, Pi, loc = data
    seq = (S + Z)[:m]
    if len(seq) < m: return None
    pw = list(Pi)
    cyc = [y]
    for i, x in enumerate(seq):
        if i > 0:
            if i < len(S) and loc[i-1] is not None: cyc.append(loc[i-1])
            else:
                if not pw: return None
                cyc.append(pw.pop())
        cyc.append(x)
    if not pw: return None
    cyc.append(pw.pop())       # wrap even, adjacent to seq[-1] and y
    return cyc

def DPi_bound_terms(n, A, data):
    y, Z, S, Pi, loc = data
    U = [x for x in A if gcd(x, 6) == 1]; k = len(U)
    T = [x for x in range(3, n+1, 6)]
    r = sum(1 for x in T if x not in A)
    a = sum(1 for x in range(2, n+1, 2) if x not in set(A))
    d2 = sum(1 for c in range(1, n.bit_length()) if (1 << c) <= n and (1 << c) not in set(A))
    DPi = sum(1 for c in loc if c is None)
    Lg = n.bit_length() - 1
    bound = (a - d2) + r + 2*(k-1) + 1 + Lg // 4
    return DPi, bound, k, r, a, d2, len(Z)

def rand_A(n, rng, kmax=None):
    U_all = [x for x in range(1, n+1) if gcd(x, 6) == 1]
    A0 = [x for x in range(1, n+1) if gcd(x, 6) > 1]
    k = rng.randint(1, kmax if kmax else len(U_all))
    U = rng.sample(U_all, k)
    # adversarial-ish deletions: prefer rung candidates, powers of 2, T near powers
    pool = A0[:]
    if rng.random() < .5:
        pref = [x for x in A0 if is_pow2(x) or x % 6 in (2, 4)]
        D = rng.sample(pref, min(k-1, len(pref)))
    else:
        D = rng.sample(pool, k-1)
    if rng.random() < .3 and 3 not in D and len(D) > 0: pass
    A = sorted(set(A0) - set(D) | set(U))
    return A

if __name__ == "__main__":
    rng = random.Random(7)
    # 1) whenever build() returns a cycle it is valid; 2) D_Pi bound lemma; 3) small-k theorem
    ncyc = nbnd = nthm = 0
    for trial in range(1500):
        n = rng.randint(6, 3000)
        Lg = n.bit_length() - 1
        A = rand_A(n, rng, kmax=rng.choice([None, max(1, Lg//4), 3]))
        assert len(A) == f(n) + 1
        data = setup(n, A)
        DPi, bound, k, r, a, d2, t = DPi_bound_terms(n, A, data)
        assert DPi <= bound, ('bound violated', n, DPi, bound)
        nbnd += 1
        thm_applies = (k <= Lg // 4) and t == 0
        for m in range(1, n//6 + 1):
            cyc = build(n, A, m, data)
            if cyc is not None:
                verify_cycle(A, cyc, 2*m+1); ncyc += 1
            elif thm_applies:
                raise SystemExit('THEOREM FAILURE n=%d m=%d A-units=%s' % (n, m, [x for x in A if gcd(x,6)==1]))
        if thm_applies: nthm += 1
    print('verified cycles:', ncyc, ' bound checks:', nbnd, ' sets where small-k theorem applies:', nthm)
    # n=17220 example: pure monotone chain fails (chain_counterex.py), Theorem E succeeds
    n = 17220
    A0 = [x for x in range(1, n+1) if gcd(x, 6) > 1]
    A = sorted(set(A0) - {12819, 12825, 17205, 17211} | {12815, 17215, 5, 7, 11})
    data = setup(n, A)
    for m in (1, 2, n//6 - 1, n//6):
        cyc = build(n, A, m, data); verify_cycle(A, cyc, 2*m+1)
    print('n=17220 example: Theorem E cycles verified for m in {1,2,q-1,q}; D_Pi =',
          sum(1 for c in data[4] if c is None))
