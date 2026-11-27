#!/usr/bin/env python3
"""Exact (Fraction/int) re-implementation of src/certify_883_bulk.py and src/defect.py, P0=31, eta=1/10.
usage: exact_cert.py MODE   (MODE = left [pessimistic quantile ties, default] | right [numpy side='right' ties])"""
import sys, itertools
from fractions import Fraction as Fr
from bisect import bisect_left, bisect_right
from multiprocessing import Pool
MODE = sys.argv[1] if len(sys.argv) > 1 else 'left'
P0, ETA, EPS, MC, H = 31, Fr(1,10), Fr(464, 10**8), 200, Fr(1,20)
PR = [5,7,11,13,17,19,23,29,31]
Mprod = 1
for p in PR: Mprod *= p
assert Mprod == 33426748355
K = 10*Mprod            # value scale: every val*K is an integer
G = 240000              # position lattice (1/G)
SC = K*K*G
sig = []
for bits in itertools.product((0,1), repeat=len(PR)):
    dn = 1; rn = 1
    for p,b in zip(PR,bits):
        dn *= 1 if b else p-1
        rn *= (p-1) if b else p
    sig.append((max(Fr(1,2), (1-ETA)*Fr(rn,Mprod)), Fr(dn,Mprod)))
assert sum(m for _,m in sig) == 1
sig.sort(key=lambda t: t[0])
VALS = [v for v,_ in sig]; MASS = [m for _,m in sig]
def pop(total):
    V = [Fr(1,2)] + VALS
    C = []; acc = 6*EPS
    C.append(acc)
    for m in MASS:
        acc += total*m; C.append(acc)
    return V, C
UV, UC = pop(2); TV, TC = pop(1)
def toint(x, scale):
    y = Fr(x)*scale; assert y.denominator == 1, (x, scale); return int(y)
UVI = [toint(v,K) for v in UV]; TVI = [toint(v,K) for v in TV]
_bis = bisect_left if MODE == 'left' else bisect_right
_cache = {}
def Qi(which, n):   # quantile at position n/G, returns int value*K
    key = (which, n)
    r = _cache.get(key)
    if r is None:
        V, C, VI = (UV, UC, UVI) if which == 0 else (TV, TC, TVI)
        r = VI[min(_bis(C, Fr(n, G)), len(V)-1)]; _cache[key] = r
    return r
def cells(which, A, B):   # A,B lattice ints
    if B - A <= 0: return [], 0
    w = B - A
    assert (w*1) % MC == 0
    return [Qi(which, A + w*i//MC) for i in range(MC)], w   # width in lattice = w/MC
def interleave_prod(x):
    n = len(x); seq = [0]*n
    seq[0::2] = x[::-1][:(n+1)//2]; seq[1::2] = x[:n//2]
    return [seq[i]*seq[i+1] for i in range(n-1)]
def marg(kl, rh, dE, dS, muh, j):
    """exact margin before the -2/M allowance, in SC units (int); None if infeasible; 'inf' if no demands"""
    t = muh - j
    if t > 1 - rh: return None
    kl_, rh_, j_, t_ = toint(kl,G), toint(rh,G), toint(j,G), toint(t,G)
    thr1 = toint(dE+dS, SC); thr2 = toint(rh+t, SC); thrE = toint(dE, SC)
    LB = []; Wt = []
    bx, bw = cells(0, kl_-j_, kl_)
    tx, tw = cells(1, G-rh_-t_, G-rh_)
    def wsc(w):
        assert (w*K*K) % MC == 0; return w*K*K//MC
    if len(bx) > 1:
        for v in interleave_prod(bx):
            LB.append(max(0, 3*v*G - thr1) + max(0, v*G - thr2)); Wt.append(wsc(bw))
    if len(tx) > 1:
        for v in interleave_prod(tx):
            LB.append(max(0, 2*v*G - thrE)); Wt.append(wsc(tw))
    if not LB: return 'inf'
    order = sorted(range(len(LB)), key=LB.__getitem__)
    s = 0; best = None
    for i in order:
        s += Wt[i]
        d = LB[i] - s
        if best is None or d < best: best = d
    return best
ALLOW = Fr(2, MC)
def box_list():
    out = []
    for i in range(40):
        for l in range(min(i,19)+1):
            for c in range(20):
                out.append((i,l,c))
    return out
def do_box(ilc):
    i,l,c = ilc
    a = Fr(i,20); b = Fr(l,20); cc = Fr(c,20)
    kl = a; kh = a+H; rl = b; rh = min(b+H, kh, Fr(1)); muh = cc+H
    d = kh-rl; dE = min(d, Fr(2)); dS = min(d-dE, Fr(1))
    jlo = max(Fr(0), muh-(1-rh)); jhi = min(kl, muh)
    if jhi < jlo: return (ilc, 'strip', None)
    best = None
    for q in range(13):
        j = jlo + (jhi-jlo)*q/12
        m = marg(kl, rh, dE, dS, muh, j)
        if m is None: continue
        if m == 'inf': m = 99*SC
        if best is None or m > best: best = m
    if best is None: return (ilc, 'nojfeasible', None)
    return (ilc, 'ok', Fr(best, SC) - ALLOW)
def strip_check():
    res = []
    for q in range(1, 201):
        k = Fr(q, 200)
        m = marg(k, k, Fr(0), Fr(0), Fr(1), k)
        res.append((k, 99 if m == 'inf' else (Fr(m, SC) - ALLOW) if m is not None else None))
    return res
# ---------------- defect ----------------
def Fmass(V, C, y):
    i = bisect_left(V, y); return Fr(0) if i == 0 else C[i-1]
def Qf(V, C, s, side):
    idx = bisect_left(C, s) if side == 'left' else bisect_right(C, s)
    return V[min(idx, len(V)-1)]
def defect():
    worst = None; fails = []; nb = 0
    X = [Fr(1,2) + Fr(i,50) for i in range(26)]
    for i in range(40):
        kl = Fr(i,20); kh = kl + H
        if kl == 0: continue
        rs = Qf(UV, UC, kl, 'left')
        r2 = Qf(UV, UC, max(Fr(0), kl-Fr(1,100)), MODE)
        for l in range(min(i,19)+1):
            b = Fr(l,20); rl = b; rh = min(b+H, kh, Fr(1)); d = kh-rl
            dE = min(d, Fr(2)); dS = min(d-dE, Fr(1)); nb += 1
            best = Fr(-9); opt=None
            for x in X:
                FT = Fmass(TV, TC, x)
                if (rs-FT)-rh > 0:
                    v = min(2*rs*x-dE, 3*rs*r2-dE-dS, (rs-FT)-rh)
                    if v > best: best, opt = v, ('TU', x)
            for y in X:
                FU = Fmass(UV, UC, y)
                if kl-FU-2*(1-rs) > 0:
                    v = min(3*rs*r2-d, 3*y*r2-d, kl-FU-2*(1-rs))
                    if v > best: best, opt = v, ('UU', y)
            if worst is None or best < worst[0]: worst = (best, (kl, b), opt)
            if best <= 0: fails.append((kl, b))
    return nb, worst, fails
if __name__ == '__main__':
    with Pool(4) as pool:
        res = pool.map(do_box, box_list(), chunksize=50)
    ok = [r for r in res if r[1] == 'ok']; strip = [r for r in res if r[1] == 'strip']
    other = [r for r in res if r[1] == 'nojfeasible']
    w = min(ok, key=lambda r: r[2])
    bad = [r for r in ok if r[2] <= 0]
    print(f"MODE={MODE} boxes={len(res)} ok={len(ok)} strip={len(strip)} nojfeasible={len(other)} failing(<=0)={len(bad)}")
    print("WORST bulk margin exact:", w[2], "=", float(w[2]), "box (a,b,c)/20 =", w[0])
    print("worst >= 0.0624 ?", w[2] >= Fr(624,10000))
    sc = strip_check(); ws = min(sc, key=lambda t: t[1])
    print("STRIP worst:", ws[1], "=", float(ws[1]), "at kappa", ws[0])
    nb, dw, df = defect()
    print(f"DEFECT boxes={nb} worst min-LB exact={dw[0]} = {float(dw[0])} at (kappa,rho_T)={dw[1]} option={dw[2]} fails={len(df)}")
    print("defect >= 0.1429 ?", dw[0] >= Fr(1429,10000))
