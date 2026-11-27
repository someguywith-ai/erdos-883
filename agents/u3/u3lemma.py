#!/usr/bin/env python3
"""U3: stress test of the abstract Cell Lemma (U3 form) for ARBITRARY nondecreasing g (not just the model quantile).
Window length ell (q-units), M cells c_a = g(a w), w = ell/M; real z_r = g(ell - (N-r)/q), r=1..N (extremal list),
N <= floor(ell q)+1, wq >= 1.  LB = product (WLOG: any nondecreasing LB function gives the same threshold sets).
Shapes:  B  bridge   real [e0]+IL(z_1..z_{N-1})+[z_N]   model [e0]+IL(c_0..c_{M-2})+[c_{M-1}]   D=2w  claim E=0
         K  full     real [e0]+IL(z_1..z_N)+[e1]        model [e0]+IL(c_0..c_{M-1})+[e1]        D=w   claim E=1
         L  bulk     real IL(z_1..z_N)                   model IL(c_0..c_{M-1})                  D=w   claim E=1
need = max_v [count(v) - q(Mass(v)+D) - RUNS(v)]  must be <= E.   Random + hill-climbing over g, M, N, q."""
import random, sys, math
from fractions import Fraction as F
from bisect import bisect_right

def IL(x):
    m = len(x); s = [None] * m; s[0::2] = x[::-1][:(m + 1) // 2]; s[1::2] = x[:m // 2]; return s

def need(gsteps, ell, M, q, N, shape, e0, e1):
    # g(s) = number of step points <= s  (integer-valued, nondecreasing), plus 1
    def g(s): return 1 + bisect_right(gsteps, s)
    w = ell / M
    c = [g(a * w) for a in range(M)]
    z = [g(ell - F(N - r) / q) for r in range(1, N + 1)]
    u = 1 / q
    if shape == 'B':
        rp = [e0] + IL(z[:-1]) + [z[-1]]; mp = [e0] + IL(c[:-1]) + [c[-1]]; D = 2 * w; ends = True
    elif shape == 'K':
        rp = [e0] + IL(z) + [e1]; mp = [e0] + IL(c) + [e1]; D = w; ends = True
    else:
        rp = IL(z); mp = IL(c); D = w; ends = False
    real = sorted(rp[i] * rp[i + 1] for i in range(len(rp) - 1))
    items = []; chains = {0: [], 1: []}
    L = len(mp) - 1
    for i in range(L):
        p = mp[i] * mp[i + 1]
        if ends and (i == 0 or i == L - 1): items.append((p, u))
        else:
            items.append((p, w)); ii = i - 1 if ends else i
            chains[ii % 2].append(p)
    vs = sorted(set(real) | set(p for p, _ in items))
    best = None
    for v in vs:
        cnt = bisect_right(real, v)
        mass = sum(wt for p, wt in items if p <= v)
        runs = 0
        for ch in chains.values():
            prev_in = False
            for p in ch:
                isin = p <= v
                if isin and not prev_in: runs += 1
                prev_in = isin
        val = cnt - q * (mass + D) - runs
        if best is None or val > best: best = val
    return best

def rand_inst(rng):
    M = rng.choice([2, 3, 4, 5, 6, 8, 10, 16, 20])
    q = F(rng.randint(30, 400), rng.choice([1, 2, 3, 6]))
    wq = F(rng.randint(6, 40), 6)                 # w q in [1, 6.7]
    w = wq / q; ell = M * w
    Nmax = math.floor(ell * q) + 1
    N = rng.randint(max(2, Nmax - 3), Nmax)
    nst = rng.randint(1, 3 * M)
    steps = sorted(rng.choice([F(rng.randint(0, M), 1) * w + F(rng.randint(-2, 2), 1) / q,
                               F(rng.randint(0, 10**6), 10**6) * ell]) for _ in range(nst))
    shape = rng.choice('BKL')
    e0 = rng.randint(1, 3 * M); e1 = rng.randint(1, 3 * M)
    return [steps, ell, M, q, N, shape, e0, e1]

E = {'B': 0, 'K': 1, 'L': 1}
if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    worst = {s: (-99, None) for s in 'BKL'}
    for tr in range(trials):
        inst = rand_inst(rng)
        val = need(*inst)
        # hill-climb: perturb step points
        for it in range(25):
            st2 = list(inst[0]); k = rng.randrange(len(st2)) if st2 else None
            mv = rng.random()
            if k is not None and mv < 0.5:
                st2[k] = st2[k] + F(rng.choice([-1, 1]), rng.choice([1, 2, 3])) / inst[3]
            elif mv < 0.8: st2.append(F(rng.randint(0, 10**6), 10**6) * inst[1])
            elif st2: st2.pop(k)
            st2.sort()
            i2 = [st2] + inst[1:]
            v2 = need(*i2)
            if v2 >= val: inst, val = i2, v2
        s = inst[5]
        if val > worst[s][0]: worst[s] = (val, inst)
        if val > E[s]: print('VIOLATION', s, float(val), inst, flush=True)
    for s in 'BKL':
        v, inst = worst[s]
        print(s, 'max need', float(v), '(claimed E =', E[s], ')', 'at M,q,N,ell*q =',
              inst[2], inst[3], inst[4], float(inst[1] * inst[3]) if inst else None)
