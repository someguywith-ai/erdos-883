#!/usr/bin/env python3
"""P1: bisection for the least n (within one e-plateau) at which every box of a critical set has exact per-threshold
slack G_pv >= GAP demands, ALL options evaluated exactly (both models).  Then scans every n in [n*-SCAN, n*-1]
(critical boxes, all options) to confirm none of them passes.
usage: p1bisect.py M RES GAP lo hi crit.json [SCAN]"""
import sys, json
from fractions import Fraction as F
import p1core as C, os
FORM = os.environ.get('FORM', 'pv')   # pv: per-threshold Cell Lemma form; mv: S2's max-RUNS form (more conservative)
M = int(sys.argv[1]); RES = int(sys.argv[2]); GAP = F(sys.argv[3]); lo = int(sys.argv[4]); hi = int(sys.argv[5])
crit = [tuple(F(z) for z in b) for b in json.load(open(sys.argv[6]))]
SCAN = int(sys.argv[7]) if len(sys.argv) > 7 else 0
assert C.W2(lo) == C.W2(hi) and max(5, C.Wn(lo)) == max(5, C.Wn(hi))
def boxval(ctx, u, e, box):
    bE = None; bB = None
    for o in C.options_explicit():
        st = C.build_explicit(ctx, box, *o)
        if st is None: continue
        C.compress(st); s = C.slack_pv(st, u, e, RES) if FORM == 'pv' else C.slack(st, u, e, RES)
        if bE is None or s > bE[0]: bE = (s, o, C.slack(st, u, e, RES))
    for jj in range(13):
        st = C.build_bulk(ctx, box, jj)
        if st is None: continue
        C.compress(st); s = C.slack_pv(st, u, e, RES) if FORM == 'pv' else C.slack(st, u, e, RES)
        if bB is None or s > bB[0]: bB = (s, jj, C.slack(st, u, e, RES))
    return bE, bB
def gap(n, verbose=False):
    u = F(6, n); e = 2**C.W2(n); ctx = C.Ctx(u, M, Wexp=max(5, C.Wn(n))); q = F(n, 6)
    worst = None
    for b in crit:
        bE, bB = boxval(ctx, u, e, b)
        for fam, r in (('E', bE), ('B', bB)):
            g = None if r is None else r[0] * q
            if g is None: g = F(-10**9)
            if worst is None or g < worst[0]: worst = (g, fam, b, r[1] if r else None, (r[2] * q) if r else None)
    if verbose:
        print(f'  n={n}: worst gap {float(worst[0]):.4f} demands ({worst[1]} box {[str(z) for z in worst[2]]} opt {worst[3]}; S2-form {float(worst[4]) if worst[4] is not None else None})', flush=True)
    return worst[0]
glo = gap(lo, True); ghi = gap(hi, True)
assert glo < GAP <= ghi
while hi - lo > 1:
    mid = (lo + hi) // 2
    g = gap(mid, True)
    if g >= GAP: hi = mid
    else: lo = mid
print(f'[FORM={FORM} M={M} RES={RES} GAP>={GAP}] least passing n on crit set (bisection) = {hi}', flush=True)
gap(hi, True)
if SCAN:
    passing = [n for n in range(hi - SCAN, hi) if gap(n) >= GAP]
    print(f' scan every n in [{hi-SCAN},{hi-1}]: passing n = {passing}', flush=True)
