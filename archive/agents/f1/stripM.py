#!/usr/bin/env python3
"""F1: strip certificate with the smallest admissible M per sub-box (same M in both windows), M in Ms.
Mirrors MidBox.stripSubG (= m1strip.subbox with ctx_for replaced by ctxForM).  usage: stripM.py N1 N2 out.json"""
import sys, json, time
from fractions import Fraction as F
sys.path.insert(0, '/home/user/erdos883/agents/m1')
import m1core as C
N1, N2 = int(sys.argv[1]), int(sys.argv[2]); OUT = sys.argv[3]
H = F(1, 20); G = F(1, 200); u = F(6, N1); q1 = F(N1, 6)
e = F(2 ** C.W2(N2)); THR = 2 ** max(5, C.Wn(N2)) + 2
DIST = C.TwoSidedDist(N1, N2)
Ms = [12, 25, 50, 100, 200, 400]
def G_of(st):
    C.compress(st); return C.slack_pv(st, u, e, 16, 6)
def sub(kl, kh, rl, rh, mulo, Mb, Mt):
    d = min(kh - rl, H); SH = 4 * u
    c0 = C.Ctx(DIST, u, 400, THR); rs, x, y = c0.xy(kl, rh)
    bwin = (kl - SH - kh, kl - SH); twin = (rl - rh - SH, 1 - rh - SH)
    for w, M in ((bwin, Mb), (twin, Mt)):
        if not (2 <= M <= 400 and M + 2 <= (w[1] - w[0]) * q1): return None
    cb = C.Ctx(DIST, u, Mb, THR); ct = C.Ctx(DIST, u, Mt, THR)
    gTU = [G_of(C.build_windows(cb, ct, rs, x, 'TU', o, bwin, twin, d, F(0))) for o in (0, 1)] if x is not None else []
    gUU = [G_of(C.build_windows(cb, ct, rs, y, 'UU', o, bwin, twin, d, F(0))) for o in (0, 1)] if y is not None else []
    gUU0 = [G_of(C.build_windows(cb, ct, rs, y, 'UU', 0, bwin, None, d, F(0), uut0=True))] if y is not None else []
    g1 = max(gTU + gUU) if gTU + gUU else None
    ok = g1 is not None and g1 >= 0
    if kh >= mulo:
        g0 = max(gTU + gUU0) if gTU + gUU0 else None
        ok = ok and g0 is not None and g0 >= 0
    return ok
t0 = time.time(); res = {}
for ia in range(1, 20):
    a = F(ia, 20); b = a; hs = []
    for i in range(10):
        kl = a + G * i; kh = kl + G
        for j in range(10):
            rl = b + G * j
            if not rl < min(b + H, kh): continue
            rh = min(rl + G, kh, b + H, F(1))
            got = None
            SH = 4 * u
            mxb = min(400, int(kh * q1) - 2); mxt = min(400, int((1 - rl) * q1) - 2)
            cands = sorted({(a, b) for a in Ms + [mxb] for b in Ms + [mxt]}, key=lambda p: (p[0] + p[1], p))
            for Mb, Mt in cands:
                if sub(kl, kh, rl, rh, F(19, 20), Mb, Mt): got = (Mb, Mt); break
            hs.append(got)
    res[ia] = hs
    print(ia, hs, flush=True)
json.dump({'N1': N1, 'N2': N2, 'res': res}, open(OUT, 'w'))
print('time', round(time.time() - t0), 'fails', sum(h is None for v in res.values() for h in v))
