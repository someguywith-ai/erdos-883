#!/usr/bin/env python3
"""U1: real-A strip test at large n via exact candidate counts + Lemma G (sorted sizes >= i).
usage: u1_lemmaG_big.py n ntrials seed"""
import sys, random, math
from math import gcd
from u1_realA import World, strategy, build_A, primes5
def Ecount(N):  # #{x<=N: x = 2,4 mod 6}
    a, b = divmod(N, 6); return 2 * a + (1 if b >= 2 else 0) + (1 if b >= 4 else 0)
def count(n, g_primes, evens, delset):
    ps = sorted(set(g_primes)); tot = 0
    for mask in range(1 << len(ps)):
        d = 1; sgn = 1
        for i, p in enumerate(ps):
            if mask >> i & 1: d *= p; sgn = -sgn
        tot += sgn * ((n // d) // 2 if evens else Ecount(n // d))
    # remove deleted candidates coprime to g
    tot -= sum(1 for x in delset if all(x % p for p in ps) and (evens or x % 6 in (2, 4)))
    return tot
n, ntr, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed); Wd = World(n); q = Wd.q; fq = math.floor(q)
unitset = set(Wd.units); P5 = {x: primes5(x) for x in Wd.units + Wd.T}
worst = None
for tr in range(ntr):
    k = rng.randint(math.ceil(0.05 * float(q)), fq) if tr % 3 else rng.randint(math.ceil(0.45*float(q)), math.ceil(0.75*float(q)))
    D = 0 if rng.random() < 0.5 else rng.randint(0, math.floor(float(q) / 20) - 1)
    uc = rng.choice(['lowcert', 'no1low', 'share', 'random']); tc = rng.choice(['heavy', 'kill']); ec = 'smooth'
    U, TA, delE, Aset = build_A(Wd, k, D, uc, tc, ec, rng)
    for m in (fq, math.ceil(0.95 * float(q))):
        out, why = strategy(Wd, U, TA, delE, m, 'light')
        if out is None: print("NO DEFECT", n, k, D, m, uc, tc); continue
        cyc = out[0]; mm = len(cyc) - 1
        pairs = [(cyc[i], cyc[i + 1]) for i in range(1, mm)] + [(cyc[-1], cyc[0])]
        sizes = sorted(count(n, P5[a] + P5[b], a in unitset and b in unitset, delE) for a, b in pairs)
        sl = min(s - (i + 1) for i, s in enumerate(sizes))
        rec = (sl, k, D, m, uc, tc, out[1], out[2], out[3])
        if worst is None or sl < worst[0]: worst = rec
        print(n, "k", k, "D", D, "m", m, uc, tc, "shape", out[1], "eU", out[2], "eT", out[3], "LemmaG slack", sl, flush=True)
print("WORST", worst)
