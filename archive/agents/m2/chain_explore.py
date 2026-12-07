"""Exploration: monotone-chain cycle forms P, W, W' for Erdos #883.
Odd cycle C_{2m+1}: odds x_0<...<x_m (monotone chain, connector even in each open
interval (x_i,x_{i+1}) coprime to both) with gcd(x_0,x_m)=1   [form P]
or wrap forms W/W'.  Disjointness of connectors is automatic (disjoint intervals)."""
import sys, random
from math import gcd

def f(n): return n//2 + n//3 - n//6

def analyse(n, A):
    Aset = set(A)
    odds = sorted(x for x in A if x % 2)
    evs = sorted(x for x in A if x % 2 == 0)
    M = len(odds)
    idx = {x:i for i,x in enumerate(odds)}
    # step[i][j]: exists even e in A, odds[i]<e<odds[j], gcd(e, xi*xj)=1
    import bisect
    step = [[False]*M for _ in range(M)]
    for i in range(M):
        xi = odds[i]
        lo = bisect.bisect_right(evs, xi)
        # evens coprime to xi in increasing order
        cand = [e for e in evs[lo:] if gcd(e, xi) == 1]
        for j in range(i+1, M):
            xj = odds[j]
            for e in cand:
                if e > xj: break
                if gcd(e, xj) == 1:
                    step[i][j] = True; break
    # R[i][j] bitmask of path lengths from i to j (increasing)
    R = [[0]*M for _ in range(M)]
    for i in range(M):
        R[i][i] = 1
        for j in range(i+1, M):
            acc = 0
            for l in range(i, j):
                if R[i][l] and step[l][j]:
                    acc |= R[i][l] << 1
            R[i][j] = acc
    return odds, evs, step, R

def forms(n, A, m, odds, evs, R):
    M = len(odds)
    for i in range(M):
        for j in range(i+1, M):
            if (R[i][j] >> m) & 1 and gcd(odds[i], odds[j]) == 1:
                return 'P'
    for i in range(M):
        for j in range(i, M):
            if not (R[i][j] >> (m-1)) & 1: continue
            x0, x1 = odds[i], odds[j]
            outE = [e for e in evs if (e < x0 or e > x1) and gcd(e, x1) == 1]
            outE2 = [e for e in evs if (e < x0 or e > x1) and gcd(e, x0) == 1]
            for y in odds:
                if x0 <= y <= x1: continue
                if gcd(y, x0) == 1 and any(gcd(e, y) == 1 for e in outE):
                    return 'W'
                if gcd(y, x1) == 1 and any(gcd(e, y) == 1 for e in outE2):
                    return 'W2'
    return None

def maxchain(R):
    best = 0
    for row in R:
        for b in row:
            if b: best = max(best, b.bit_length()-1)
    return best

def R_of(odds, evs, excl=None):
    import bisect
    od = [x for x in odds if x != excl]
    M = len(od)
    step = [[False]*M for _ in range(M)]
    for i in range(M):
        xi = od[i]
        lo = bisect.bisect_right(evs, xi)
        cand = [e for e in evs[lo:] if gcd(e, xi) == 1]
        for j in range(i+1, M):
            xj = od[j]
            for e in cand:
                if e > xj: break
                if gcd(e, xj) == 1:
                    step[i][j] = True; break
    R = [[0]*M for _ in range(M)]
    for i in range(M):
        R[i][i] = 1
        for j in range(i+1, M):
            acc = 0
            for l in range(i, j):
                if R[i][l] and step[l][j]:
                    acc |= R[i][l] << 1
            R[i][j] = acc
    return od, R

def forms2(n, A, ms):
    """return dict m -> form name or None"""
    odds = sorted(x for x in A if x % 2)
    evs = sorted(x for x in A if x % 2 == 0)
    res = {}
    od, R = R_of(odds, evs)
    M = len(od)
    todo = []
    for m in ms:
        ok = None
        for i in range(M):
            for j in range(i+1, M):
                if (R[i][j] >> m) & 1 and gcd(od[i], od[j]) == 1:
                    ok = 'P'; break
            if ok: break
        res[m] = ok
        if not ok: todo.append(m)
    if not todo: return res
    units = [x for x in odds if x % 3]
    for y in units:
        od, R = R_of(odds, evs, excl=y)
        M = len(od)
        for m in list(todo):
            done = False
            for i in range(M):
                for j in range(i, M):
                    if not (R[i][j] >> (m-1)) & 1: continue
                    x0, x1 = od[i], od[j]
                    for (a, b) in ((x0, x1), (x1, x0)):
                        if gcd(y, a) != 1: continue
                        if any((e < x0 or e > x1) and gcd(e, b*y) == 1 for e in evs):
                            done = True; break
                    if done: break
                if done: break
            if done:
                res[m] = 'W'; todo.remove(m)
        if not todo: break
    return res
