#!/usr/bin/env python3
"""P1 exact certification run over the 12,180-box grid (or a subset) at one reference point.
usage: p1run.py N M [RES=16] [--e E] [--thr THRcoef] [--boxes file.json] [--out out.json] [--np 2] [--full T]
  u = 6/N (exact), e = 2^W2(N) unless --e, THR coefficient 2^max(5,W(N))+2 unless --thr.
  Per box (explicit-defect model and bulk model separately): options are tried in a hint order (floats are used ONLY to
  order candidates; every reported number is exact Fraction arithmetic); the box value is the max over evaluated options
  of the exact per-threshold slack G_pv (Cell Lemma (d) applied per threshold v).  If the best hinted value is below
  T demands (default 60) ALL options are evaluated exactly.  Also reported: S2's max-RUNS form G_mv of the same option.
Gap in demands = G * q."""
import sys, json, os, argparse, time
from fractions import Fraction as F
from multiprocessing import Pool
import p1core_eps as C

ap = argparse.ArgumentParser()
ap.add_argument('N', type=int); ap.add_argument('M', type=int); ap.add_argument('RES', type=int, nargs='?', default=16)
ap.add_argument('--e', default=None); ap.add_argument('--thr', default=None); ap.add_argument('--boxes', default=None)
ap.add_argument('--out', default=None); ap.add_argument('--np', type=int, default=2); ap.add_argument('--full', type=int, default=60)
ap.add_argument('--hint', default='/home/user/erdos883/agents/o1/tmp/scr_82558_M400.json')
A = ap.parse_args()
N = A.N; M = A.M; RES = A.RES; u = F(6, N)
e = F(A.e) if A.e else F(2**C.W2(N))
thr = F(A.thr) if A.thr else F(2**max(5, C.Wn(N)) + 2)
HINT = {}
try:
    d = json.load(open(A.hint))
    for b, r in d['explicit']:
        if r[0] == 'ok': HINT['E' + ','.join(b)] = [(k, jj, o) for (_, k, jj, o) in r[1]]
    for b, r in d['bulk']:
        if r[0] == 'ok': HINT['B' + ','.join(b)] = [jj for (_, jj) in r[1]]
except Exception as ex:
    print('no hint', ex)
ctx = None; CTXS = {}
def init():
    global ctx
    for m in (M, M // 2, M // 4, M // 8):
        CTXS[m] = C.Ctx(u, m, THRcoef=thr)
    ctx = CTXS[M]
def ev_explicit(box, opt):
    st = C.build_explicit(ctx, box, *opt)
    if st is None: return None
    C.compress(st)
    return (C.slack_pv(st, u, e, RES), C.slack(st, u, e, RES), st['runs'])
def ev_bulk(box, jj):
    st = C.build_bulk(ctx, box, jj)
    if st is None: return None
    C.compress(st)
    return (C.slack_pv(st, u, e, RES), C.slack(st, u, e, RES), st['runs'])
def work(box):
    # M is a free per-box proof parameter: if no option satisfies the Cell Lemma hypothesis N >= M at this M
    # (happens only for mu_hi = 1/20 boxes, where j + t = 1/20 < 2(M+2)/q), retry with M/2, M/4, M/8.
    global ctx
    for m in (M, M // 2, M // 4, M // 8):
        ctx = CTXS[m]
        r = work1(box)
        if r[1] == 'strip' or (r[2] is not None and r[3] is not None): break
    ctx = CTXS[M]
    return r[0], r[1], (None if r[2] is None else tuple(r[2]) + (m,)), r[3]
def work1(box):
    key = ','.join(str(z) for z in box)
    kl, rh, dE, dS, muh, jlo, jhi = C.boxpar(box)
    if jhi < jlo: return key, 'strip', None, None
    res = {}
    for fam, opts, allopts, fn in (('E', HINT.get('E' + key, []), C.options_explicit(), ev_explicit),
                                   ('B', HINT.get('B' + key, []), list(range(13)), ev_bulk)):
        best = None; nev = 0; done = set()
        for o in list(opts):
            o = tuple(o) if isinstance(o, list) else o
            done.add(o); r = fn(box, o); nev += 1
            if r is not None and (best is None or r[0] > best[0]): best = (r[0], r[1], r[2], o)
        if best is None or best[0] * (N / F(6)) < A.full:
            for o in allopts:
                if o in done: continue
                r = fn(box, o); nev += 1
                if r is not None and (best is None or r[0] > best[0]): best = (r[0], r[1], r[2], o)
        res[fam] = None if best is None else (str(best[0] * F(N, 6)), str(best[1] * F(N, 6)), best[2], best[3], nev)
    return key, 'ok', res['E'], res['B']
if __name__ == '__main__':
    t0 = time.time()
    bx = C.boxes()
    if A.boxes:
        sel = set(tuple(b) for b in json.load(open(A.boxes)))
        bx = [b for b in bx if tuple(str(z) for z in b) in sel]
    with Pool(A.np, initializer=init) as P:
        out = P.map(work, bx, chunksize=8)
    per = {k: (s, E, B) for k, s, E, B in out}
    nstrip = sum(1 for k, s, E, B in out if s == 'strip')
    def summ(idx, name):
        vals = [(F(r[idx][0]), F(r[idx][1]), k, r[idx][2], r[idx][3]) for k, *r in [(k, E, B) for k, s, E, B in out if s == 'ok'] if r[idx] is not None]
        nopt = sum(1 for k, s, E, B in out if s == 'ok' and (E, B)[idx] is None)
        vals.sort()
        neg = sum(1 for v in vals if v[0] < 0); lt5 = sum(1 for v in vals if v[0] < 5)
        print(f' {name}: boxes {len(vals)} no-option {nopt}; worst G_pv gap {float(vals[0][0]):.4f} demands (= {vals[0][0]}) at {vals[0][2]} RUNS {vals[0][3]} opt {vals[0][4]}; S2-form gap of that option {float(vals[0][1]):.4f}; #gap<0: {neg}; #gap<5: {lt5}')
        print('   boxes certified with a smaller per-box M:', sorted(set(r[idx][-1] for k, s, *r in [(k, s, E, B) for k, s, E, B in out if s == 'ok'] if r[idx] is not None and idx == 0 and len(r[idx]) > 5)))
        print('   5 worst:', [(v[2], round(float(v[0]), 3), round(float(v[1]), 3), v[3]) for v in vals[:5]])
        return vals
    print(f'[P1 exact N={N} M={M} RES={RES} e={e} THRcoef={thr} u=6/N] boxes {len(bx)} strip {nstrip} time {time.time()-t0:.0f}s')
    vE = summ(0, 'explicit'); vB = summ(1, 'bulk')
    allok = all(v[0] >= 0 for v in vE + vB) and all(E is not None and B is not None for k, s, E, B in out if s == 'ok')
    print(' ALL BOXES PASS (G_pv >= 0, exact):', allok, '; min gap over both models:', float(min(vE[0][0], vB[0][0])))
    if A.out:
        json.dump({'N': N, 'M': M, 'RES': RES, 'e': str(e), 'thr': str(thr), 'per': per}, open(A.out, 'w'))
