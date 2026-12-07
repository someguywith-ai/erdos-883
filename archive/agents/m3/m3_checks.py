#!/usr/bin/env python3
"""M3: sanity checks for the boundary-regime theorem (agents/m3/m3_boundary.tex).

Run:  nice python3 -I m3_checks.py      (pure Python, < 100 MB, a few minutes)

Checks (numbering follows the .tex file):
  C1  class counts |U(n)|, |T(n)|, f(n) and the residue characterisation of the two
      boundary conditions (Lemma 2.1), for every n <= 200000.
  C2  consecutive units are coprime (Lemma 3.1), every unit pair below 2*10^6.
  C3  Theorem 3.2 (case K): the cycle (1,u_1,...,u_2m) is a valid C_{2m+1} inside every A
      containing U(n), for every n <= 3000 with n mod 6 != 0 and every 1 <= m <= n/6;
      plus a negative control at n = 0 mod 6, m = n/6.
  C4  Lemma 4.1 (restriction): for every n in [12, 200000] with n mod 6 in {3,4,5}, the
      worst case of |A cap [1,n']| - (f(n')+1) is >= 0, and the derived facts
      (Rr(n',A'') = a, 6a <= n', m <= n'/6, n' >= n0 whenever n >= n0).
  C5  Theorem 4.2 on random instances: for random boundary instances (case R) with n in
      [12, 3000], build A'' explicitly, check it is an instance at n' of the stated kind.
  C6  End to end, small n: for n in [12, 41], random boundary instances (both cases) and
      every m in [2, n/6]: the case-K cycle is checked directly; for case R, a C_{2m+1}
      is found by exhaustive search in A'' and checked to be a cycle in A.
  C7  Swap lemma (Lemma 5.1): random cycles, replacing x by y with rad(y) | x.
"""
import random
from math import gcd

random.seed(883)
N0 = 81578


def f(n):
    return n // 2 + n // 3 - n // 6


def units(n):
    return [x for x in range(1, n + 1) if x % 6 in (1, 5)]


def nU(n):
    return n - f(n)


def nT(n):
    return (n + 3) // 6


def is_unit(x):
    return x % 6 in (1, 5)


def is_T(x):
    return x % 6 == 3


def check_cycle(c, A):
    L = len(c)
    assert len(set(c)) == L, "not injective"
    assert all(x in A for x in c), "vertex not in A"
    for i in range(L):
        assert gcd(c[i], c[(i + 1) % L]) == 1, ("not coprime", c[i], c[(i + 1) % L])


# ---------------------------------------------------------------- C1
def C1(NMAX=200000):
    cU = cT = 0
    for n in range(1, NMAX + 1):
        if is_unit(n):
            cU += 1
        if is_T(n):
            cT += 1
        assert cU == nU(n) and cT == nT(n)
        a, b = divmod(n, 6)
        assert cU == 2 * a + (b >= 1) + (b >= 5)
        assert cT == a + (b >= 3)
        # 3(|U|-1) <= n and 6(|T|-1) <= n always
        assert 3 * (cU - 1) <= n and 6 * (cT - 1) <= n
        assert (3 * cU > n) == (b in (1, 2, 5))
        assert (6 * cT > n) == (b in (3, 4, 5))
        if b != 0:
            assert cU >= 2 * a + 1
    print(f"C1 ok: counts and residue characterisation, n <= {NMAX}")


# ---------------------------------------------------------------- C2
def C2(X=2 * 10 ** 6):
    prev = 1
    cnt = 0
    for x in range(5, X + 1):
        if is_unit(x):
            assert x - prev in (2, 4) or prev == 1
            assert gcd(prev, x) == 1
            prev = x
            cnt += 1
    print(f"C2 ok: {cnt} consecutive unit pairs below {X} coprime")


# ---------------------------------------------------------------- C3
def caseK_cycle(n, m):
    U = units(n)
    return [1] + U[1:2 * m + 1]


def C3(NMAX=3000):
    tot = 0
    for n in range(7, NMAX + 1):
        if n % 6 == 0:
            continue
        U = units(n)
        Aset = set(U)  # worst case: only what the theorem guarantees
        for m in range(1, n // 6 + 1):
            c = caseK_cycle(n, m)
            assert len(c) == 2 * m + 1
            # explicit formula used for the Lean construction: c_i = 3i + 1 + (i mod 2)
            assert c == [3 * i + 1 + (i % 2) for i in range(2 * m + 1)]
            assert c[-1] == 6 * m + 1 <= n
            check_cycle(c, Aset)
            tot += 1
    # negative control: n = 6a, m = a needs 2a+1 units but |U| = 2a
    bad = 0
    for n in range(12, 600, 6):
        if len(units(n)) < 2 * (n // 6) + 1:
            bad += 1
    assert bad == len(range(12, 600, 6))
    print(f"C3 ok: {tot} case-K cycles (n <= {NMAX}); control: n=0 mod 6 lacks units in all {bad} cases")


# ---------------------------------------------------------------- C4
def C4(NMAX=200000):
    cnt = 0
    for n in range(12, NMAX + 1):
        a, b = divmod(n, 6)
        if b < 3:
            continue
        np_ = 6 * a + 2
        top = range(np_ + 1, n + 1)
        nonT_top = sum(1 for x in top if not is_T(x))
        slack = (f(n) + 1 - nonT_top) - (f(np_) + 1)
        assert slack == (1 if b in (3, 4) else 0), (n, slack)
        assert nT(np_) == a and 6 * a <= np_ and np_ // 6 == n // 6
        assert np_ < n and np_ >= n - 3
        if n >= N0:
            assert np_ >= N0
        cnt += 1
    print(f"C4 ok: restriction counts for {cnt} values n in [12,{NMAX}] with n mod 6 in {{3,4,5}}")


# ---------------------------------------------------------------- C5
def random_caseR(n):
    """Random instance with T cap A empty, 3k <= n (so 6r > n needs n mod 6 in 3,4,5)."""
    E = [x for x in range(1, n + 1) if x % 2 == 0]
    U = units(n)
    need = f(n) + 1
    # k between |T|+1 and |U| ... choose k, then D = k-1-|T|
    while True:
        k = random.randint(nT(n) + 1, len(U))
        D = k - 1 - nT(n)
        if D <= len(E) and 3 * k <= n:
            break
    A = set(random.sample(U, k)) | set(random.sample(E, len(E) - D))
    assert len(A) == need
    return A


def reduce_caseR(n, A):
    a = n // 6
    np_ = 6 * a + 2
    pool = sorted(x for x in A if x <= np_)
    assert len(pool) >= f(np_) + 1
    A2 = set(random.sample(pool, f(np_) + 1))
    return np_, A2


def C5(trials=3000):
    nK = 0
    for _ in range(trials):
        a = random.randint(2, 499)
        b = random.choice((3, 4, 5))
        n = 6 * a + b
        A = random_caseR(n)
        assert 6 * sum(1 for x in range(1, n + 1) if is_T(x) and x not in A) > n
        np_, A2 = reduce_caseR(n, A)
        assert A2 <= A and max(A2) <= np_ and len(A2) == f(np_) + 1
        r2 = sum(1 for x in range(1, np_ + 1) if is_T(x) and x not in A2)
        k2 = sum(1 for x in A2 if is_unit(x))
        assert r2 == a and 6 * r2 <= np_
        assert k2 == 1 + (np_ // 2 - sum(1 for x in A2 if x % 2 == 0)) + r2
        if 3 * k2 > np_:
            nK += 1
            assert set(units(np_)) <= A2
    print(f"C5 ok: {trials} random case-R reductions ({nK} landed in case K at n')")


# ---------------------------------------------------------------- C6
def find_cycle(A, L):
    V = sorted(A)
    adj = {x: [y for y in V if y != x and gcd(x, y) == 1] for x in V}
    for s in V:  # s = smallest vertex of the cycle
        path = [s]
        used = {s}

        def dfs():
            u = path[-1]
            if len(path) == L:
                return gcd(u, s) == 1
            for w in adj[u]:
                if w > s and w not in used:
                    path.append(w); used.add(w)
                    if dfs():
                        return True
                    path.pop(); used.discard(w)
            return False

        if dfs():
            return list(path)
    return None


def random_caseK(n):
    U = units(n)
    nonU = [x for x in range(1, n + 1) if not is_unit(x)]
    A = set(U) | set(random.sample(nonU, f(n) + 1 - len(U)))
    return A


def C6(per_n=6):
    cK = cR = 0
    for n in range(12, 42):
        b = n % 6
        for _ in range(per_n):
            for case in ("K", "R"):
                if case == "K" and b in (1, 2, 5):
                    A = random_caseK(n)
                    assert 3 * sum(1 for x in A if is_unit(x)) > n
                    for m in range(2, n // 6 + 1):
                        check_cycle(caseK_cycle(n, m), A)
                        cK += 1
                if case == "R" and b in (3, 4, 5):
                    A = random_caseR(n)
                    np_, A2 = reduce_caseR(n, A)
                    for m in range(2, n // 6 + 1):
                        if 3 * sum(1 for x in A2 if is_unit(x)) > np_:
                            c = caseK_cycle(np_, m)
                        else:
                            c = find_cycle(A2, 2 * m + 1)
                        assert c is not None, (n, sorted(A), m)
                        check_cycle(c, A2)
                        check_cycle(c, A)
                        cR += 1
    print(f"C6 ok: {cK} case-K and {cR} case-R (n,A,m) end-to-end, n in [12,41]")


# ---------------------------------------------------------------- C7
def rad_divides(y, x):
    # every prime factor of y divides x  <=>  y | x^e for large e
    g = gcd(y, x)
    while g > 1:
        while y % g == 0:
            y //= g
        g = gcd(y, x)
    return y == 1


def C7(trials=20000):
    done = 0
    for _ in range(trials):
        n = random.randint(20, 400)
        L = random.choice((3, 5, 7, 9))
        # random coprime cycle by rejection
        for _try in range(200):
            c = random.sample(range(1, n + 1), L)
            if all(gcd(c[i], c[(i + 1) % L]) == 1 for i in range(L)):
                break
        else:
            continue
        i = random.randrange(L)
        x = c[i]
        ys = [y for y in range(1, n + 1) if y not in c and rad_divides(y, x)]
        if not ys:
            continue
        y = random.choice(ys)
        c2 = c[:]
        c2[i] = y
        check_cycle(c2, set(c2))
        done += 1
    print(f"C7 ok: {done} swaps x -> y with rad(y) | x preserve the cycle")


if __name__ == "__main__":
    C1()
    C2()
    C3()
    C4()
    C5()
    C6()
    C7()
    print("ALL CHECKS PASSED")
