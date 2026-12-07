#!/usr/bin/env python3
"""U3: adversarial search for the abstract Cell Lemma with g piecewise constant on cells (g(s)=c_{floor(s/w)}),
the extremal case given the cell values. Hill-climb over nondecreasing integer cell vectors c, q, N.
Reports max need = max_v [count - q(Mass+D) - KR*RUNS] for KR=1 (the lemma) and KR=0 (power check)."""
import random, sys, math
from fractions import Fraction as F
from bisect import bisect_right
import u3lemma as L0

def need(c, wq, q, N, shape, e0, e1, KR=1):
    M = len(c); w = wq / q; ell = M * w; u = 1 / q
    def g(s):
        a = math.floor(s / w)
        return c[min(max(a, 0), M - 1)]
    z = [g(ell - F(N - r) / q) for r in range(1, N + 1)]
    IL = L0.IL
    if shape == 'B': rp = [e0] + IL(z[:-1]) + [z[-1]]; mp = [e0] + IL(c[:-1]) + [c[-1]]; D = 2 * w; ends = True
    elif shape == 'K': rp = [e0] + IL(z) + [e1]; mp = [e0] + IL(c) + [e1]; D = w; ends = True
    else: rp = IL(z); mp = IL(c); D = w; ends = False
    real = sorted(rp[i] * rp[i + 1] for i in range(len(rp) - 1))
    items = []; chains = {0: [], 1: []}; Lm = len(mp) - 1
    for i in range(Lm):
        p = mp[i] * mp[i + 1]
        if ends and (i == 0 or i == Lm - 1): items.append((p, u))
        else:
            items.append((p, w)); ii = i - 1 if ends else i; chains[ii % 2].append(p)
    best = None
    for v in sorted(set(real) | set(p for p, _ in items)):
        cnt = bisect_right(real, v); mass = sum(wt for p, wt in items if p <= v)
        runs = 0
        for ch in chains.values():
            pi = False
            for p in ch:
                isin = p <= v
                if isin and not pi: runs += 1
                pi = isin
        val = cnt - q * (mass + D) - KR * runs
        if best is None or val > best: best = val
    return best

E = {'B': 0, 'K': 1, 'L': 1}
if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); KR = int(sys.argv[3])
    worst = {s: (-99, None) for s in 'BKL'}
    for tr in range(trials):
        M = rng.choice([3, 4, 5, 6, 8, 10, 12, 16])
        q = F(rng.randint(40, 300), rng.choice([1, 2, 3, 6]))
        wq = F(rng.randint(6, 24), 6) if rng.random() < 0.7 else F(rng.randint(1000, 3000), 1000)
        ell_q = M * wq; Nmax = math.floor(ell_q) + 1
        N = rng.randint(max(2, Nmax - 2), Nmax)
        shape = rng.choice('BKL')
        c = sorted(rng.randint(1, 12) for _ in range(M)); e0 = rng.randint(1, 30); e1 = rng.randint(1, 30)
        val = need(c, wq, q, N, shape, e0, e1, KR)
        for it in range(60):
            c2 = list(c); k = rng.randrange(M); c2[k] += rng.choice([-2, -1, 1, 2]); c2 = sorted(max(1, x) for x in c2)
            e02 = max(1, e0 + rng.choice([-1, 0, 1])); e12 = max(1, e1 + rng.choice([-1, 0, 1]))
            N2 = min(Nmax, max(2, N + rng.choice([-1, 0, 0, 0, 1])))
            v2 = need(c2, wq, q, N2, shape, e02, e12, KR)
            if v2 >= val: c, e0, e1, N, val = c2, e02, e12, N2, v2
        if val > worst[shape][0]: worst[shape] = (val, (c, float(wq), q, N, Nmax, e0, e1))
        if KR == 1 and val > E[shape]: print('VIOLATION', shape, float(val), c, wq, q, N, e0, e1, flush=True)
    for s in 'BKL': print('KR', KR, s, 'max need', float(worst[s][0]), 'E', E[s], worst[s][1])
