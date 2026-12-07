#!/usr/bin/env python3
"""V5: independent stress test of U3's Cell Lemma inside M1's interval-exact model at small n.
For a box/option/M certified by M1, build worst-case real lists (equality in (H1)), several N (top sub-windows,
Step 0), random upward perturbations; real path in the model's shape; count real pairs with LB <= v for every v and
compare with  q*Mass_int(v) + q*D + #end(v) + RUNS(v) + E  (E = 1, U3; C0 = 6 is what the certificate pays).
Mass/RUNS evaluated by my own code from the class list (not runs_at_keys)."""
import sys, math, random, json
from bisect import bisect_right
from fractions import Fraction as F
sys.path.insert(0, '/home/user/erdos883/agents/m1')
import m1core as C

def my_runs(st, v):
    ch = {}
    for (lb, _, _), tg in zip(st['items'], st['tags']):
        if tg is None: continue
        ch.setdefault(tg[:2], {})[tg[2]] = lb
    R = 0
    for d in ch.values():
        prev = False
        for c in sorted(d):
            sel = d[c] <= v
            if sel and not prev: R += 1
            prev = sel
    return R

def model_bound(st, v, q):
    cf = sum((wf for lb, wf, wu in st['items'] if lb <= v), F(0))
    cu = sum(wu for lb, wf, wu in st['items'] if lb <= v)
    return q * cf, cu, my_runs(st, v)

def real_path(dist, kind, orient, bp, j, t, q, SH, Nb, Nt, rs, p, pert, rng):
    kl, rh, dE, dS, muh, jlo, jhi = bp
    def win(fam, lo, hi, N):
        l = hi - lo
        vals = []
        for r in range(1, N + 1):
            s = lo + l - F(N - r) / q
            if pert and rng.random() < pert: s += F(rng.randint(0, 40)) / q
            vals.append(dist.Q(fam, s))
        vals.sort(); return vals
    uut0 = (kind == 'UU' and t == 0)
    z = win('U', kl - SH - j, kl - SH, Nb) if Nb > 0 else []
    if uut0:
        bpath = [p] + C.iseq(z) + [rs]; bend = None
    elif len(z) >= 2: bpath = [rs] + C.iseq(z[:-1]) + [z[-1]]; bend = z[-1]
    elif len(z) == 1: bpath = [rs, z[0]]; bend = z[0]
    else: bpath = [rs]; bend = rs
    lbs = []
    for i in range(len(bpath) - 1):
        pr = bpath[i] * bpath[i + 1]
        lbs.append(C.pos0(3 * pr - dE - dS) + C.pos0(pr - rh - t))
    if t > 0:
        w = win('T', 1 - rh - t - SH, 1 - rh - SH, Nt)
        s0 = C.iseq(w); s1 = s0[::-1] if orient else s0
        seq = [p] + s1 + [bend]
        for i in range(len(seq) - 1):
            lbs.append(2 * seq[i] * seq[i + 1] - dE)
    return lbs

if __name__ == '__main__':
    N1, N2, gridfile, nbox, seed = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
    rng = random.Random(seed)
    dist = C.TwoSidedDist(N1, N2)
    u1 = F(6, N1); H = F(1, 20)
    THR = 2 ** max(5, C.Wn(N2)) + 2
    d = json.load(open(gridfile))
    res = sorted([r for r in d['res'] if r[1] == 'ok'], key=lambda r: F(r[2][0]))
    pick = res[:nbox] + rng.sample(res[nbox:], nbox)
    worst = None; nchk = 0; viol1 = 0; viol6 = 0
    for box, _, (gap, opt, M) in pick:
        a, b, c = [F(z) for z in box]
        kind, jj, o = opt
        kh = a + H if a + H < 2 else 2 + u1
        bp = C.boxpar_gen(a, kh, b, b + H, c + H)
        ctx = C.Ctx(dist, u1, M, THR)
        st = C.build_explicit(ctx, bp, kind, jj, o)
        kl, rh, dE, dS, muh, jlo, jhi = bp
        j = st['j']; t = st['t']
        p = st['x'] if kind == 'TU' else st['y']; rs = st['rs']
        keys = sorted(set(lb for lb, _, _ in st['items']))
        for n in (N1, (N1 + N2) // 2, N2):
            q = F(n, 6)
            uut0 = (kind == 'UU' and t == 0)
            Nbmax = math.floor(j * q) + 1 if st['nb'] > 0 else 0
            Ntmax = math.floor(t * q) + 1 if t > 0 else 0
            for (Nb, Nt, pert) in [(Nbmax, Ntmax, 0), (max(Nbmax - 1, 0), Ntmax, 0), (Nbmax, max(Ntmax - 1, 0), 0),
                                   (max(Nbmax - 7, 0), max(Ntmax - 3, 0), 0), (Nbmax, Ntmax, 0.3), (Nbmax, Ntmax, 0.05)]:
                if kind == 'TU' and t > 0 and Nt == 0: continue
                lbs = real_path(dist, kind, o, bp, j, t, q, 4 * u1, Nb, Nt, rs, p, pert, rng)
                lbs.sort()
                vs = sorted(set(lbs) | set(keys))
                for v in vs:
                    cnt = bisect_right(lbs, v)
                    qm, cu, R = model_bound(st, v, q)
                    base = qm + q * st['D'] + cu + R
                    ex = cnt - base           # must be < E = 1 (U3), <= 6 (C0)
                    nchk += 1
                    if ex >= 1: viol1 += 1
                    if ex > 6: viol6 += 1
                    if worst is None or ex > worst[0]: worst = (float(ex), box, opt, M, n, Nb, Nt, pert, float(v))
    print(f'[V5 cellsim] N1={N1} N2={N2} boxes={len(pick)} checks={nchk} viol(E=1)={viol1} viol(C0=6)={viol6}')
    print(' worst excess count - (qMass+qD+#end+RUNS):', worst)
