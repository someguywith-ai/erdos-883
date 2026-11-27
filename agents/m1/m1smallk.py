#!/usr/bin/env python3
"""M1: small-kappa certificate (regime 1 <= k < h q), replacing S1's Theorem S (which used P1's CRT model and
R5's Lemma 1.8 with J ~ 513 jumps), in the Cell-Lemma framework with the interval-exact two-sided distribution.
Valid for every n in [N1, N2].

Strategy (S1, unchanged): a = |T_A|, j = max(1, m+1-a) <= r+1 <= k, t = m+1-j; bridges = any j units incl. u*;
tau_def in T_A coprime to u*; block = tau_def + the t-1 largest-rho elements of T_A minus tau_def (heavy/light
interleave); no T-links.  Demands: the t-2 interior block pairs (base list, E-type) plus s <= r+2 inserted demands
(tau_def-pair, pad, j-1 <= r links), each with at least I = 2 v_min^2 q - D_E - e candidates.
Base list model: T positions [rl - rh - SH, 1 - rh - SH] (all non-forced survivors fit: a-1 <= (1-rl) q; top rank
>= N_T - r - 1 >= (1 - rh - SH) q), bulk-shape Cell Lemma, LB 2cc' - d with d = h - rl >= D_E/q.
Conditions per sub-box rho_T in [rl, rh] (side g, covering [0, h)):
   (i)  G_pv(base) >= (rh q1 + 2) u         [Shift Lemma, Delta >= s]
   (ii) 2 v_min^2 - d - e u >= rh + 2u       [Shift Lemma, I >= s]
   (iii) q1 v_min - 2^{W-1} - 1/3 - rh q2 >= 1   [defect partner exists; deleted T <= r < rh q(n) <= rh q2]
usage: python3 -I m1smallk.py N1 N2 [--h 1/20] [--g 1/200]"""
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
u = F(6, N1); q1 = F(N1, 6); q2 = F(N2, 6)
e = F(2 ** C.W2(N2)); W = C.Wn(N2); THR = 2 ** max(5, W) + 2
DIST = C.TwoSidedDist(N1, N2)
vmin = min(DIST.v2['U'][0], DIST.v2['T'][0])

if __name__ == '__main__':
    t0 = time.time(); worst = None; fails = []; rl = F(0)
    while rl < H:
        rh = min(rl + G, H); SH = 4 * u; d = H - rl
        twin = (rl - rh - SH, 1 - rh - SH)
        M = min(A.Mmax, int((twin[1] - twin[0]) * q1) - 2)
        ctx = C.Ctx(DIST, u, M, THR)
        st = C.build_tonly(ctx, twin, d); C.compress(st)
        g = C.slack_pv(st, u, e, A.RES, A.C0)
        need = rh + 2 * u
        c1 = g - need
        c2 = 2 * vmin * vmin - d - e * u - need
        c3 = q1 * vmin - F(2 ** (W - 1)) - F(1, 3) - rh * q2 - 1
        ok = c1 >= 0 and c2 >= 0 and c3 >= 0
        if not ok: fails.append((str(rl), float(c1 * q1), float(c2 * q1), float(c3)))
        if worst is None or c1 < worst[0]: worst = (c1, rl, M, c2, c3)
        rl += G
    print(f'[M1 small-kappa] N1={N1} N2={N2} h={H} g={G} e={e} W={W} v_min={vmin}={float(vmin):.5f} '
          f'RES={A.RES} FAIL={len(fails)} time={time.time()-t0:.0f}s')
    print(f' min slack of (i) (demands): {float(worst[0] * q1):.3f} at rl={worst[1]} (M={worst[2]}); '
          f'(ii) slack {float(worst[3] * q1):.1f} demands; (iii) slack {float(worst[4]):.1f}')
    if fails: print(' FAIL:', fails)
    print(' SMALL-KAPPA PASSES:', not fails)
