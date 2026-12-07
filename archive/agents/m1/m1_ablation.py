#!/usr/bin/env python3
"""M1: what is binding at n0 = 81,578?  Ablation of P1's model at P1's worst box (3/5, 0, 19/20), M = 400.
Rows: P1 model exactly (reproduces 5.0562 demands); eta-discount removed (cert = max(1/2, rho_31), NOT a valid model,
diagnostic only); CRT atoms removed; both removed; interval-exact model (valid) at n0.  Gap = max over P1's 52
options of G_pv, in demands.  Also: the same box at smaller n with the exact model, and the crit boxes on wider
intervals are in out_grid_*.txt."""
import sys
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
import m1core as C
N = 81578; u = F(6, N); q = F(N, 6); H = F(1, 20)
bp = C.boxpar_gen(F(3, 5), F(3, 5) + H, F(0), H, F(1))
def gap(dist, tau, e=F(256)):
    b = C.best_option([C.Ctx(dist, u, 400, 34)], bp, u, e, 16, tau=tau)
    return float(b[0] * q), b[1]
rows = [('P1 model (eta=1/10, CRT atoms 533/q,799/q, eps, tau)', C.CRTDist(u), F(35, 10**6)),
        ('eta = 0 (diagnostic)', C.CRTDist(u, eta=F(0)), F(35, 10**6)),
        ('CRT atoms = 0, eps = 0 (diagnostic)', C.CRTDist(u, eps=F(0), cU=0, cT=0), F(35, 10**6)),
        ('eta = 0 and atoms = 0 (diagnostic)', C.CRTDist(u, eps=F(0), eta=F(0), cU=0, cT=0), F(0)),
        ('interval-exact two-sided model at n = n0 (valid)', C.TwoSidedDist(N, N), F(0))]
for name, d, tau in rows:
    g, opt = gap(d, tau)
    print(f'{name:58s} gap {g:12.3f} demands  (G_pv = {g/float(q):.5f} q)  option {opt}')
