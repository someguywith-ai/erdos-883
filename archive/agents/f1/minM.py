#!/usr/bin/env python3
"""F1: for each non-strip box of interval [N1,N2], find the cheapest passing (M, option) (smallest M first),
using M1's exact code (m1core, TwoSidedDist) with M1's pass criterion (G_pv >= 0 and side_ok).
Also records the number of Hall items (cost proxy).  usage: minM.py N1 N2 out.json [np]"""
import sys, json, time
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0, '/home/user/erdos883/agents/m1')
import m1core as C
N1, N2 = int(sys.argv[1]), int(sys.argv[2]); OUT = sys.argv[3]; NP = int(sys.argv[4]) if len(sys.argv) > 4 else 2
CUSH = int(sys.argv[5]) if len(sys.argv) > 5 else 2   # demands of margin (fixed-point tables, fast sweep)
H = F(1, 20); u1 = F(6, N1); q1 = F(N1, 6)
e = F(2 ** C.W2(N2)); THR = 2 ** max(5, C.Wn(N2)) + 2
Ms = [12, 25, 50, 100, 200, 400]
CTXS = None
def init():
    global CTXS
    D = C.TwoSidedDist(N1, N2); CTXS = [C.Ctx(D, u1, M, THR) for M in Ms]
def side_ok(st):
    rk = C.runs_at_keys(st); rmax = max(rk) if rk else 0
    return q1 / 5 - 2 >= e + 16 + 6 + rmax + q1 * st['D']
def work(ix):
    ia, ib, ic = ix
    a, b, c = F(ia, 20), F(ib, 20), F(ic, 20)
    kh = a + H if a + H < 2 else 2 + u1
    bp = C.boxpar_gen(a, kh, b, b + H, c + H)
    if bp[6] < bp[5]: return (ix, 'strip', None)
    for ctx in CTXS:
        best = None
        for opt in C.options_explicit():
            st = C.build_explicit(ctx, bp, *opt)
            if st is None: continue
            C.compress(st); g = C.slack_pv(st, u1, e, 16, 6)
            if g * q1 >= CUSH and side_ok(st):
                L = len(st['items'])
                if best is None or L < best[3] or (L == best[3] and g > best[0]): best = (g, opt, ctx.M, L)
        if best is not None:
            return (ix, 'ok', (str(best[0] * q1), best[1], best[2], best[3]))
    return (ix, 'FAIL', None)
if __name__ == '__main__':
    t0 = time.time()
    boxes = [(ia, ib, ic) for ia in range(1, 40) for ib in range(0, 20) for ic in range(20) if ib <= ia]
    with Pool(NP, initializer=init) as P: res = P.map(work, boxes, chunksize=8)
    json.dump({'N1': N1, 'N2': N2, 'res': res}, open(OUT, 'w'))
    import collections
    print(N1, N2, 'time', round(time.time() - t0), collections.Counter(r[1] for r in res),
          collections.Counter(r[2][2] for r in res if r[2]), 'items total', sum(r[2][3] for r in res if r[2]))
