#!/usr/bin/env python3
"""M1: exact box-regime certificate with the INTERVAL-EXACT rho distribution, valid for every n in [N1, N2].

usage: python3 -I m1run.py N1 N2 [--h 1/20] [--Ms 400,200,100,50,25,12] [--RES 16] [--np 2] [--cushion 40]
                                  [--boxes file.json] [--out file.json]

Certified quantity per box (P1's G_pv, Cell Lemma (d) per threshold), evaluated with
  u1 = 6/N1 (largest u on the interval), e = max_{n in [N1,N2]} 2^{W2(n)} = 2^{W2(N2)},
  THR coefficient 2^{max(5, W(N2))} + 2, tau = 0 (no Z2 for n < P7), model CDF F(y) = #{x <= N2: rho(x) <= y}/q1.
Box grid: P1's grid with side h (kappa in [h, 2), rho_T < min(kappa + h, 1), mu < 1); strip boxes (jhi < jlo) are
reported separately (they are handled by the strip certificate m1strip.py).
For each box the options (kind, j-index, orientation) x M are tried; the box passes if some option has G_pv >= 0.
If an option reaches `cushion` demands we stop early (the reported value is then a lower bound for the box);
otherwise all options are evaluated and the reported value is the exact maximum over the option set.
Also checked per passing option: the Shift-Lemma side condition of the tight-option rule,
   (1/5) q1 - 2 >= e + RES + C0 + RUNS_max + q1 * D   (P1 Section 3, 'side condition'),
which is needed because the tight-option extras have LB >= q/5 only."""
import sys, json, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
import m1core as C

ap = argparse.ArgumentParser()
ap.add_argument('N1', type=int); ap.add_argument('N2', type=int)
ap.add_argument('--h', default='1/20'); ap.add_argument('--Ms', default='400,200,100,50,25,12')
ap.add_argument('--RES', type=int, default=16); ap.add_argument('--C0', type=int, default=6)
ap.add_argument('--np', type=int, default=2); ap.add_argument('--cushion', type=float, default=40)
ap.add_argument('--boxes', default=None); ap.add_argument('--out', default=None)
A = ap.parse_args()
N1, N2 = A.N1, A.N2; H = F(A.h); Ms = [int(x) for x in A.Ms.split(',')]
u1 = F(6, N1); q1 = F(N1, 6)
e = F(2 ** C.W2(N2)); THR = 2 ** max(5, C.Wn(N2)) + 2
CTXS = None

def init():
    global CTXS
    D = C.TwoSidedDist(N1, N2)
    CTXS = [C.Ctx(D, u1, M, THR) for M in Ms]

def grid():
    out = []; a = H
    while a < 2:
        b = F(0)
        while b < min(a + H, 1):
            c = F(0)
            while c < 1:
                out.append((a, b, c)); c += H
            b += H
        a += H
    return out

ORDER = [('TU', jj, o) for jj in (3, 8, 5, 10, 12, 0, 1, 2, 4, 6, 7, 9, 11) for o in (0, 1)] + \
        [('UU', jj, o) for jj in (12, 0, 8, 4, 10, 2, 6, 1, 3, 5, 7, 9, 11) for o in (0, 1)]

def side_ok(st, g):
    """tight-option side condition: q1/5 - 2 >= e + RES + C0 + RUNS_max + q1*D  (only needed for tight options;
    we check it for every option used, which is conservative)."""
    rk = C.runs_at_keys(st); rmax = max(rk) if rk else 0
    return q1 / 5 - 2 >= e + A.RES + A.C0 + rmax + q1 * st['D']

def work(box):
    a, b, c = box
    # boundary (RegimeBoundary): kappa <= N_U(n)/q(n) <= 2 + (2/3)u <= 2 + u1, so the last kappa-box is closed at 2 + u1;
    # rho_T <= 1 + u/2 is covered by the rho_T-box [19/20, 1] (rh is capped at 1, which only affects T-windows and
    # T-links, both empty/zero when t = 0 is forced; see m1_lower_n0.tex, Lemma on boundary points).
    kh = a + H if a + H < 2 else 2 + u1
    bp = C.boxpar_gen(a, kh, b, b + H, c + H)
    if bp[6] < bp[5]: return (box, 'strip', None)
    best = None
    for ctx in CTXS:
        for opt in ORDER:
            st = C.build_explicit(ctx, bp, *opt)
            if st is None: continue
            C.compress(st)
            g = C.slack_pv(st, u1, e, A.RES, A.C0)
            if g >= 0 and not side_ok(st, g): g = F(-1)          # treat as failing
            if best is None or g > best[0]: best = (g, opt, ctx.M)
            if best[0] * q1 >= A.cushion: break
        if best is not None and best[0] * q1 >= A.cushion: break
    if best is None: return (box, 'noopt', None)
    return (box, 'ok' if best[0] >= 0 else 'FAIL', (str(best[0] * q1), best[1], best[2]))

if __name__ == '__main__':
    t0 = time.time()
    bx = grid()
    if A.boxes:
        sel = set(tuple(F(z) for z in b) for b in json.load(open(A.boxes)))
        bx = [b for b in bx if b in sel]
    with Pool(A.np, initializer=init) as P:
        res = P.map(work, bx, chunksize=16)
    strip = [r for r in res if r[1] == 'strip']; noopt = [r for r in res if r[1] == 'noopt']
    fails = [r for r in res if r[1] == 'FAIL']; ok = [r for r in res if r[1] == 'ok']
    vals = sorted(((F(r[2][0]), r[0], r[2][1], r[2][2]) for r in ok + fails), key=lambda z: z[0])
    print(f'[M1 interval-exact] N1={N1} N2={N2} h={H} Ms={Ms} e={e} THR={THR} RES={A.RES} C0={A.C0} '
          f'boxes={len(bx)} strip={len(strip)} noopt={len(noopt)} FAIL={len(fails)} time={time.time()-t0:.0f}s')
    if vals:
        print(' min gap (demands, exact):', float(vals[0][0]), 'at', [str(z) for z in vals[0][1]], vals[0][2], 'M', vals[0][3])
        print(' 8 worst:', [([str(z) for z in v[1]], round(float(v[0]), 2), v[2], v[3]) for v in vals[:8]])
    if noopt: print(' no-option boxes:', [[str(z) for z in r[0]] for r in noopt[:20]])
    if fails: print(' FAILING boxes:', [([str(z) for z in r[0]], r[2]) for r in fails[:40]])
    print(' ALL NON-STRIP BOXES PASS:', not fails and not noopt)
    if A.out:
        json.dump({'N1': N1, 'N2': N2, 'h': str(H), 'res': [([str(z) for z in r[0]], r[1], r[2]) for r in res]},
                  open(A.out, 'w'))
