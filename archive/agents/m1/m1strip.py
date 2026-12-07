#!/usr/bin/env python3
"""M1: strip certificate (replaces O3's strip theorem, which used P1's CRT model and Lemma A.2 with J ~ 450 jumps)
in the Cell-Lemma framework with the interval-exact two-sided distribution, for every n in [N1, N2].

Strip boxes = boxes (a, b, c) of the side-h grid with jhi < jlo (for h = 1/20: b = a, c = 19/20).
Real instances of a strip box: kappa in [a, a+h], rho_T in [b, min(b+h, kappa)], mu in [c, c+h].
They are sub-divided into sub-boxes kappa in [kl, kh], rho_T in [rl, rh] of side g.

Strategy (O3, A.5): j = min(k', m+1), t = m+1-j; TU if t >= 1 and the TU partner exists, else UU; if t = 0 and the
UU partner does not exist, fallback (j, t) = (m, 1) (a TU instance with t = 1).
Model: windows so large that every real bridge set / block is a TOP sub-window (Cell Lemma, U3 Step 0):
   bridges (non-u*, non-u'):  U positions [kl - SH - kh, kl - SH]   (k - 1 <= kh q of them, top rank >= k - 2),
   block (non-forced):        T positions [rl - rh - SH, 1 - rh - SH] (a - 1 <= (1 - rl) q of them).
Penalties: D = k-1-r <= min(kh - rl, h) q =: d q, all on E (dE = d, dS = 0) -- worst case of M3 (S2's box cover).
Links LB 3cc' - d (T-link term dropped), connectors/pads 2cc' - d.
Pass condition of a sub-box: max over {TU, UU} x orientations of G_pv >= 0  (instances with t >= 1), and, if t = 0
can occur (kh >= mu_lo), additionally max(UU0, TU) >= 0.
usage: python3 -I m1strip.py N1 N2 [--h 1/20] [--g 1/200] [--RES 16]"""
import sys, argparse, time
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
import m1core as C

ap = argparse.ArgumentParser()
ap.add_argument('N1', type=int); ap.add_argument('N2', type=int)
ap.add_argument('--h', default='1/20'); ap.add_argument('--g', default='1/200')
ap.add_argument('--RES', type=int, default=16); ap.add_argument('--C0', type=int, default=6)
ap.add_argument('--Mmax', type=int, default=400)
A = ap.parse_args()
N1, N2 = A.N1, A.N2; H = F(A.h); G = F(A.g)
u = F(6, N1); q1 = F(N1, 6)
e = F(2 ** C.W2(N2)); THR = 2 ** max(5, C.Wn(N2)) + 2
DIST = C.TwoSidedDist(N1, N2)
_ctx = {}
def ctx_for(length):
    """largest M <= Mmax with window length >= (M+2) u  (Cell Lemma hypothesis lq >= M, P1's N >= M)"""
    M = min(A.Mmax, int(length * q1) - 2)
    if M < 2: return None
    if M not in _ctx: _ctx[M] = C.Ctx(DIST, u, M, THR)
    return _ctx[M]

def strip_boxes():
    out = []; a = H
    while a < 2:
        b = F(0)
        while b < min(a + H, 1):
            c = F(0)
            while c < 1:
                bp = C.boxpar_gen(a, a + H, b, b + H, c + H)
                if bp[6] < bp[5]: out.append((a, b, c))
                c += H
            b += H
        a += H
    return out

def G_of(st):
    C.compress(st)
    return C.slack_pv(st, u, e, A.RES, A.C0)

def subbox(kl, kh, rl, rh, mulo):
    d = min(kh - rl, H); SH = 4 * u
    c0 = ctx_for(F(1))
    rs, x, y = c0.xy(kl, rh)
    bwin = (kl - SH - kh, kl - SH); twin = (rl - rh - SH, 1 - rh - SH)
    cb = ctx_for(bwin[1] - bwin[0]); ct = ctx_for(twin[1] - twin[0])
    res = {}
    for kind, p in (('TU', x), ('UU', y)):
        if p is None or cb is None or ct is None: continue
        for o in (0, 1):
            st = C.build_windows(cb, ct, rs, p, kind, o, bwin, twin, d, F(0))
            res[(kind, o)] = G_of(st)
    if y is not None and cb is not None:
        st = C.build_windows(cb, ct, rs, y, 'UU', 0, bwin, None, d, F(0), uut0=True)
        res[('UU0', 0)] = G_of(st)
    g1 = max([v for (k, o), v in res.items() if k in ('TU', 'UU')], default=None)
    need0 = kh >= mulo
    g0 = max([v for (k, o), v in res.items() if k in ('TU', 'UU0')], default=None) if need0 else None
    ok = g1 is not None and g1 >= 0 and (not need0 or (g0 is not None and g0 >= 0))
    return ok, g1, g0, x, y

if __name__ == '__main__':
    t0 = time.time(); worst = None; nsub = 0; fails = []
    for (a, b, c) in strip_boxes():
        kl = a
        while kl < a + H:
            kh = kl + G; rl = b
            while rl < min(b + H, kh):
                rh = min(rl + G, kh, b + H, F(1))
                ok, g1, g0, x, y = subbox(kl, kh, rl, rh, c)
                nsub += 1
                vals = [v for v in (g1, g0) if v is not None]
                gm = min(vals) if vals else None
                if not ok: fails.append(((str(kl), str(rl)), None if g1 is None else float(g1 * q1), None if g0 is None else float(g0 * q1)))
                if gm is not None and (worst is None or gm < worst[0]): worst = (gm, (a, b, c), kl, rl, x, y)
                rl += G
            kl += G
    print(f'[M1 strip] N1={N1} N2={N2} h={H} g={G} e={e} THR={THR} RES={A.RES} sub-boxes={nsub} FAIL={len(fails)} time={time.time()-t0:.0f}s')
    if worst: print(' min gap (demands):', float(worst[0] * q1), '=', worst[0] * q1, 'at box', [str(z) for z in worst[1]], 'kl', worst[2], 'rl', worst[3], 'x', worst[4], 'y', worst[5])
    if fails: print(' FAILING sub-boxes:', fails[:30])
    print(' STRIP PASSES:', not fails)
