#!/usr/bin/env python3
"""F1: small-kappa certificate (m1smallk.py) with the smallest admissible M per sub-box (M in Ms, 2<=M<=400,
(M+2)u1 <= window).  usage: smallkM.py N1 N2  -> prints comma list of M (or FAIL)"""
import sys
from fractions import Fraction as F
sys.path.insert(0, '/home/user/erdos883/agents/m1')
import m1core as C
N1, N2 = int(sys.argv[1]), int(sys.argv[2])
H = F(1, 20); G = F(1, 200); u = F(6, N1); q1 = F(N1, 6); q2 = F(N2, 6)
e = F(2 ** C.W2(N2)); W = C.Wn(N2); THR = 2 ** max(5, W) + 2
DIST = C.TwoSidedDist(N1, N2); vmin = min(DIST.v2['U'][0], DIST.v2['T'][0])
out = []
for i in range(10):
    rl = G * i; rh = min(rl + G, H); SH = 4 * u; d = H - rl
    twin = (rl - rh - SH, 1 - rh - SH); got = None
    for M in [12, 25, 50, 100, 200, 400]:
        if not (M + 2 <= (twin[1] - twin[0]) * q1): continue
        st = C.build_tonly(C.Ctx(DIST, u, M, THR), twin, d); C.compress(st)
        g = C.slack_pv(st, u, e, 16, 6); need = rh + 2 * u
        ok = g - need >= 0 and 2 * vmin * vmin - d - e * u - need >= 0 and q1 * vmin - 2 ** (W - 1) - F(1, 3) - rh * q2 - 1 >= 0
        if ok: got = M; break
    out.append(str(got) if got else 'FAIL')
print(','.join(out))
