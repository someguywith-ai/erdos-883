#!/usr/bin/env python3
"""V5 end-to-end test of the inherited chain (Domination + explicit-defect model + Cell Lemma + Shift + pool counts)
at small n, against M1's interval certificate.

For a box/option that M1 certifies on [N1,N2], build REAL instances A at n in [N1,N2] with parameters in the box,
run the real strategy the proof prescribes, compute
  (a) rho-only lower bounds minus e  (the list the proof claims is good, with margin), and
  (b) EXACT candidate counts in A,
and check Lemma G's hypothesis (sorted lambda_(i) >= i).  Report min slack min_i(lambda_(i) - i)."""
import sys, math, random, json
from fractions import Fraction as F
sys.path.insert(0, '/home/user/erdos883/agents/m1')
import m1core as C

def factor_table(N):
    spf = list(range(N + 1))
    for p in range(2, int(N ** .5) + 1):
        if spf[p] == p:
            for k in range(p * p, N + 1, p):
                if spf[k] == k: spf[k] = p
    return spf

def primes_ge5(x, spf):
    s = set()
    while x > 1:
        p = spf[x]; s.add(p); x //= p
    return {p for p in s if p >= 5}

def rho(x, spf):
    r = 1.0
    for p in primes_ge5(x, spf): r *= 1 - 1 / p
    return r

def IL(xs):  # ascending input -> heavy/light interleave (x_L, x_1, x_{L-1}, x_2, ...)
    return C.iseq(xs)

def instance(n, k, r, m, kind, j, t, orient, rng, adv, spf, e):
    q = n / 6
    units = [x for x in range(1, n + 1) if x % 2 and x % 3]
    Tcls = [x for x in range(3, n + 1, 6)]
    Ecls = [x for x in range(1, n + 1) if x % 6 in (2, 4)]
    Scls = [x for x in range(6, n + 1, 6)]
    key = lambda x: (rho(x, spf), x)
    us = sorted(units, key=key); ts = sorted(Tcls, key=key)
    if adv == 'worst':
        U = us[:k]; DT = set(ts[len(ts) - r:]) if r else set()
    else:
        U = sorted(rng.sample(units, k), key=key); DT = set(rng.sample(Tcls, r))
    D = k - 1 - r
    DE = min(D, len(Ecls)); DS = D - DE
    # adversary deletes the E's that are coprime to most things (largest rho) -- for exact counts
    es = sorted(Ecls, key=key)
    DEset = set(es[len(es) - DE:]) if DE else set()
    DSset = set(sorted(Scls, key=key)[len(Scls) - DS:]) if DS else set()
    TA = sorted([x for x in Tcls if x not in DT], key=key)
    EA = [x for x in Ecls if x not in DEset]; SA = [x for x in Scls if x not in DSset]
    ustar = U[-1]
    # split (S2 M4)
    if kind == 'TU':
        tact = math.floor(t * q) + 1
        jact = m + 1 - tact
        if jact < 1: jact = 1; tact = m
        if tact > len(TA): tact = len(TA); jact = m + 1 - tact
        if jact > k: return None
    else:
        tact = math.floor(t * q)
        jact = m + 1 - tact
        if tact > 0 and jact < 2: jact = 2; tact = m - 1
        if jact > k: jact = k; tact = m + 1 - k
        if tact > len(TA): return None
    if kind == 'TU' and tact < 1: return None
    if kind == 'UU' and (t > 0) != (tact > 0): return ('shape-mismatch', t, tact)
    # partner
    if kind == 'TU':
        cand = [x for x in TA if math.gcd(x, ustar) == 1]
        if not cand: return ('nopartner',)
        p = cand[-1]
        rest = [x for x in TA if x != p]
        blk = rest[len(rest) - (tact - 1):] if tact > 1 else []
        brest = [x for x in U if x != ustar]
        br = brest[len(brest) - (jact - 1):] if jact > 1 else []
        bpath = [ustar] + (IL(br[:-1]) + [br[-1]] if br else [])
        bend = bpath[-1]
        s0 = IL(blk); s1 = s0[::-1] if orient else s0
        tseq = [p] + s1 + [bend]
        block = set([p] + blk)
    else:
        cand = [x for x in U[:-1] if math.gcd(x, ustar) == 1]
        if not cand: return ('nopartner',)
        p = cand[-1]
        brest = [x for x in U if x not in (ustar, p)]
        br = brest[len(brest) - (jact - 2):] if jact > 2 else []
        blk = TA[len(TA) - tact:] if tact > 0 else []
        block = set(blk)
        if tact > 0:
            bpath = [ustar] + (IL(br[:-1]) + [br[-1]] if br else [])
            bend = bpath[-1]
            s0 = IL(blk); s1 = s0[::-1] if orient else s0
            tseq = [p] + s1 + [bend]
        else:
            bpath = [p] + IL(br) + [ustar]; tseq = []
    links = [(bpath[i], bpath[i + 1]) for i in range(len(bpath) - 1)]
    conns = [(tseq[i], tseq[i + 1]) for i in range(len(tseq) - 1)]
    assert len(links) + len(conns) == m, (len(links), len(conns), m, jact, tact)
    # rho-only LBs (demands), minus e
    lam = []
    for a, b in links:
        pr = rho(a, spf) * rho(b, spf)
        lam.append(max(0, 3 * q * pr - DE - DS) + max(0, q * pr - r - tact) - e)
    for a, b in conns:
        pr = rho(a, spf) * rho(b, spf)
        lam.append(2 * q * pr - DE - e)
    lam.sort()
    slack_rho = min(l - (i + 1) for i, l in enumerate(lam))
    # exact counts
    Aset_ev = EA + SA
    TAlink = [x for x in TA if x not in block]
    def cnt(pool, a, b):
        return sum(1 for x in pool if math.gcd(x, a * b) == 1)
    ex = [cnt(Aset_ev, a, b) + cnt(TAlink, a, b) for a, b in links] + [cnt(EA, a, b) for a, b in conns]
    # pool lemma check per demand: exact >= rho-only + e - 2^omega
    viol = 0
    for (a, b), c in zip(links, ex[:len(links)]):
        g = primes_ge5(a, spf) | primes_ge5(b, spf); rg = 1.0
        for pp in g: rg *= 1 - 1 / pp
        lb = max(0, 3 * q * rg - DE - DS - 2 ** (len(g) - 1)) + max(0, q * rg - r - tact - 2 ** (len(g) - 1))
        if c < lb - 1e-9: viol += 1
    for (a, b), c in zip(conns, ex[len(links):]):
        g = primes_ge5(a, spf) | primes_ge5(b, spf); rg = 1.0
        for pp in g: rg *= 1 - 1 / pp
        if c < 2 * q * rg - DE - (2 / 3) * 2 ** len(g) - 1e-9: viol += 1
    ex.sort()
    slack_ex = min(c - (i + 1) for i, c in enumerate(ex))
    return dict(slack_rho=slack_rho, slack_ex=slack_ex, poolviol=viol, jact=jact, tact=tact)

if __name__ == '__main__':
    N1, N2, gridfile, nbox, ninst, seed = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    rng = random.Random(seed)
    spf = factor_table(N2)
    e = 2 ** C.W2(N2)
    d = json.load(open(gridfile))
    res = [r for r in d['res'] if r[1] == 'ok']
    res.sort(key=lambda r: F(r[2][0]))
    pick = res[:nbox] + rng.sample(res[nbox:], nbox)
    H = F(1, 20); u1 = F(6, N1)
    worst = None
    for box, _, (gap, opt, M) in pick:
        a, b, c = [F(z) for z in box]
        kind, jj, o = opt
        kh = a + H if a + H < 2 else 2 + u1
        bp = C.boxpar_gen(a, kh, b, b + H, c + H)
        kl, rh, dE, dS, muh, jlo, jhi = bp
        j = jlo + (jhi - jlo) * F(jj, 12); t = muh - j
        for it in range(ninst):
            n = rng.choice([N1, N2, rng.randint(N1, N2)])
            q = n / 6
            for _ in range(200):
                k = rng.randint(math.ceil(float(a) * q), math.floor(float(kh) * q))
                r = rng.randint(math.ceil(float(b) * q), min(math.floor(float(b + H) * q), k - 1))
                m = rng.randint(max(2, math.floor(float(c) * q) + 1), min(n // 6, math.floor(float(muh) * q)))
                if r >= 0 and k >= 1 and 0 <= r <= k - 1 and k <= (n // 6) * 2 + 2: break
            else: continue
            adv = 'worst' if it % 2 == 0 else 'rand'
            out = instance(n, k, r, m, kind, float(j), float(t), o, rng, adv, spf, e)
            if out is None or not isinstance(out, dict):
                print('SKIP', box, opt, n, k, r, m, out); continue
            line = (float(F(gap)), box, opt, n, k, r, m, adv, round(out['slack_rho'], 2), out['slack_ex'], out['poolviol'], out['jact'], out['tact'])
            if out['slack_rho'] < 0 or out['slack_ex'] < 0 or out['poolviol']: print('VIOLATION', line)
            if worst is None or out['slack_rho'] < worst[8]: worst = line
            print(line, flush=True)
    print('WORST rho-only slack:', worst)
