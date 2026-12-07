#!/usr/bin/env python3
"""P1 (round 6): fully EXACT (Fraction/integer only, no floats) evaluation of the S2 box-regime certificate
(R6/R2 explicit-defect model + bulk model, CRT atoms, S2 tight-option rule, S2 Cell-Lemma allowance with RUNS computed
exactly per (box, option)), for an arbitrary number of cells M and an arbitrary rational u = 1/q (q = n/6).

Differences from agents/s2/cert_s2.py + adj_margin.py (all only REMOVE options, i.e. are conservative):
  * Cell Lemma hypothesis N >= M enforced: an option is used only if every non-empty cell window has real length
    (in q-units) >= (M+2)*u, i.e. at least M+2 real elements (S2 never checked this; irrelevant at M=200 for the
    binding boxes but it matters for small j or t at M=400/800).
  * Everything exact: margins, RUNS, allowance (2nb+t)/M (UU t=0: nb/M) resp. (j+t)/M (bulk), need.
The weights of the Hall list are affine in u (end pairs have weight u = 1/q), so hall() can be evaluated at a weight
parameter uw different from the structural u (used for the piecewise-in-u argument)."""
import itertools
from fractions import Fraction as F
from bisect import bisect_left

import os
H = F(1, 20); cU = 533; cT = 799; EPS = F(os.environ.get("L14_EPS", "61/10000000")); ETA = F(1, 10); C0 = 6; TAIL = F(os.environ.get("L14_TAIL", "35/1000000"))
PR = [5, 7, 11, 13, 17, 19, 23, 29, 31]; Mp = 1
for p in PR: Mp *= p
_sig = {}
for bits in itertools.product((0, 1), repeat=len(PR)):
    dn = 1; rn = 1
    for p, b in zip(PR, bits):
        dn *= 1 if b else p - 1; rn *= (p - 1) if b else p
    v = max(F(1, 2), (1 - ETA) * F(rn, Mp)); _sig[v] = _sig.get(v, 0) + F(dn, Mp)
assert sum(_sig.values()) == 1
VALS = sorted(_sig)
V = [F(1, 2)] + VALS                     # index 0 = CRT/Rankin atom at value 1/2
def _cum(total):
    S = [F(0)]; acc = F(0)
    for v in VALS: acc += total * _sig[v]; S.append(acc)
    return S
SU = _cum(2); ST = _cum(1)               # C_k = atom + S_k
X = [F(1, 2) + F(i, 100) for i in range(51)]

def W2(n):
    ps = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]; best = 0
    def rec(i, pa, pb, c):
        nonlocal best
        best = max(best, c)
        if i == len(ps) or c + len(ps) - i <= best: return
        p = ps[i]
        if pa * p <= n: rec(i + 1, pa * p, pb, c + 1)
        if pb * p <= n: rec(i + 1, pa, pb * p, c + 1)
        rec(i + 1, pa, pb, c)
    rec(0, 1, 1, 0); return best
def Wn(n):
    pr = 1; w = 0
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]:
        if pr * p <= n: pr *= p; w += 1
        else: break
    return w

def iseq(x):
    m = len(x)
    if m == 0: return []
    s = [None] * m; s[0::2] = x[::-1][:(m + 1) // 2]; s[1::2] = x[:m // 2]; return s
def pos0(x): return x if x > 0 else F(0)

def boxes():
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

def boxpar(box):
    a, b, c = box; kl = a; kh = a + H; rl = b; rh = min(b + H, kh, F(1)); muh = c + H; d = kh - rl
    dE = min(d, F(2)); dS = min(d - dE, F(1))
    jlo = max(F(0), muh - (1 - rh)); jhi = min(kl, muh)
    return kl, rh, dE, dS, muh, jlo, jhi

class Ctx:
    """structural parameters at u = 1/q (rational), M cells, existence-threshold exponent Wexp."""
    def __init__(self, u, M, Wexp=5, nmin_extra=2, THRcoef=None):
        self.u = F(u); self.M = M
        self.aU = 6 * EPS + cU * self.u; self.aT = 6 * EPS + cT * self.u
        self.W1 = self.u; self.SH = 4 * self.u; self.THR = (F(THRcoef) if THRcoef is not None else (2**Wexp + 2)) * self.u
        self.NMIN = (M + nmin_extra) * self.u      # Cell Lemma: window must hold >= M+2 real elements
    def Q(self, fam, s):                         # LEFT inverse: V[min k : atom + S_k >= s]
        S, a = (SU, self.aU) if fam == 'U' else (ST, self.aT)
        return V[min(bisect_left(S, s - a), len(V) - 1)]
    def Fm(self, fam, y):                        # mass of values < y
        S, a = (SU, self.aU) if fam == 'U' else (ST, self.aT)
        i = bisect_left(V, y); return F(0) if i == 0 else a + S[i - 1]
    def cells(self, fam, lo, hi):
        if hi <= lo: return [], F(0)
        S, a = (SU, self.aU) if fam == 'U' else (ST, self.aT)
        M = self.M; w = (hi - lo) / M; out = []; k = 0; L = len(S)
        base = lo - a
        for i in range(M):
            s = base + w * i
            while k < L and S[k] < s: k += 1
            out.append(V[min(k, len(V) - 1)])
        return out, w
    def xy(self, kl, rh):
        rs = self.Q('U', kl)
        okx = [x for x in X if (rs - self.Fm('T', x)) - rh > self.THR]
        oky = [y for y in X if kl - self.Fm('U', y) - 2 * (1 - rs) > self.THR]
        return rs, (max(okx) if okx else None), (max(oky) if oky else None)

def build_explicit(ctx, box, kind, jj, orient):
    """returns None (option not available) or dict(items=[(LB, wfix, wu)], tags=[...], D=deficit)"""
    kl, rh, dE, dS, muh, jlo, jhi = boxpar(box)
    if jhi < jlo: return None
    j = jlo + (jhi - jlo) * F(jj, 12); t = muh - j; u = ctx.u; M = ctx.M
    if t > 1 - rh or t < 0: return None
    # S2 tight-option rule
    if t >= 2 * u and t >= 1 - rh - 2 * u and (F(3, 4) - dE - dS) < F(1, 5): return None
    if j >= kl - 2 * u and (F(1, 2) - dE) < F(1, 5): return None
    if kind == 'UU' and j < 2 * u: return None
    if kind == 'TU' and j < ctx.W1: return None
    rs, x, y = ctx.xy(kl, rh)
    p = x if kind == 'TU' else y
    if p is None: return None
    nb = j if j >= 3 * ctx.W1 else F(0)
    if nb > 0 and nb < ctx.NMIN: return None          # Cell Lemma hypothesis (bridge window)
    if t > 0 and t < ctx.NMIN: return None            # Cell Lemma hypothesis (T window)
    if nb > 0: bx, bw = ctx.cells('U', kl - ctx.SH - nb, kl - ctx.SH)
    else: bx, bw = [], F(0)
    uut0 = (kind == 'UU' and t == 0)
    if len(bx) >= 2: bpath = [rs] + iseq(bx[:-1]) + [bx[-1]]; bend = bx[-1]
    elif len(bx) == 1: bpath = [rs, bx[0]]; bend = bx[0]
    else: bpath = [rs]; bend = rs
    if uut0: bpath = [y] + iseq(bx) + [rs]; bend = None
    items = []; tags = []
    if len(bpath) > 1:
        pp = [bpath[i] * bpath[i + 1] for i in range(len(bpath) - 1)]
        L = len(pp)
        for i, pr in enumerate(pp):
            lb = pos0(3 * pr - dE - dS) + pos0(pr - rh - t)
            end = (i == 0) or (i == L - 1 and L > 1)
            if end or bw == 0: items.append((lb, F(0), 1))
            else: items.append((lb, bw, 0))
            tags.append((0, (i - 1) % 2, (i - 1) // 2) if 1 <= i <= L - 2 else None)
    if t > 0:
        tx, tw = ctx.cells('T', 1 - rh - t - ctx.SH, 1 - rh - ctx.SH)
        s0 = iseq(tx); s1 = s0[::-1] if orient else s0
        seq = [x if kind == 'TU' else y] + s1 + [bend]
        pe = [seq[i] * seq[i + 1] for i in range(len(seq) - 1)]; L = len(pe); Ls = len(s0)
        for i, pr in enumerate(pe):
            lb = 2 * pr - dE
            if i == 0 or i == L - 1: items.append((lb, F(0), 1)); tags.append(None)
            else:
                items.append((lb, tw, 0)); ii = i - 1
                if orient: ii = (Ls - 2) - ii
                tags.append((1, ii % 2, ii // 2))
    elif kind == 'TU': return None
    D = (nb / M if uut0 else 2 * nb / M) + t / M
    return dict(items=items, tags=tags, D=D, j=j, t=t, nb=nb, x=x, y=y, rs=rs)

def build_bulk(ctx, box, jj):
    kl, rh, dE, dS, muh, jlo, jhi = boxpar(box)
    if jhi < jlo: return None
    j = jlo + (jhi - jlo) * F(jj, 12); t = muh - j; M = ctx.M
    if t > 1 - rh: return None
    if 0 < j < ctx.NMIN or 0 < t < ctx.NMIN: return None   # Cell Lemma hypothesis
    bx, bw = ctx.cells('U', kl - j, kl); tx, tw = ctx.cells('T', 1 - rh - t, 1 - rh)
    items = []; tags = []
    if len(bx) > 1:
        s = iseq(bx)
        for i in range(len(s) - 1):
            pr = s[i] * s[i + 1]; items.append((pos0(3 * pr - dE - dS) + pos0(pr - rh - t), bw, 0)); tags.append((0, i % 2, i // 2))
    if len(tx) > 1:
        s = iseq(tx)
        for i in range(len(s) - 1):
            pr = s[i] * s[i + 1]; items.append((2 * pr - dE, tw, 0)); tags.append((1, i % 2, i // 2))
    if not items: return None
    return dict(items=items, tags=tags, D=(j + t) / M, j=j, t=t)

def compress(st):
    """group items by LB (exact) -> sorted list of (LB, cum_fix, cum_u); RUNS exact (u-independent)."""
    g = {}
    for lb, wf, wu in st['items']:
        a = g.get(lb)
        if a is None: g[lb] = [wf, wu]
        else: a[0] += wf; a[1] += wu
    keys = sorted(g); cf = F(0); cu = 0; out = []
    for k in keys:
        cf += g[k][0]; cu += g[k][1]; out.append((k, cf, cu))
    st['grp'] = out
    st['runs'] = runs_max(st['items'], st['tags'])
    return st

def runs_max(items, tags):
    """RUNS = max_v sum over chains of #maximal runs of {c : LB_c <= v}  (sweep over events)."""
    ch = {}
    for (lb, _, _), tg in zip(items, tags):
        if tg is None: continue
        ch.setdefault(tg[:2], {})[tg[2]] = lb
    ev = {}
    for d in ch.values():
        prev = None
        for c in sorted(d):
            lb = d[c]
            if prev is None:
                ev.setdefault(lb, [0, 0])[1] += 1                     # active for v >= lb
            elif lb < prev:
                ev.setdefault(lb, [0, 0])[1] += 1; ev.setdefault(prev, [0, 0])[0] += 1   # active on [lb, prev)
            prev = lb
    cur = 0; best = 0
    for v in sorted(ev):
        cur -= ev[v][0]; cur += ev[v][1]; best = max(best, cur)
    return best

def raw_at(st, uw):
    """Hall margin WITHOUT any cell allowance, end-pair weights evaluated at uw."""
    return min(k - cf - cu * uw for k, cf, cu in st['grp'])

def slack(st, uw, e, RES):
    """adjusted margin minus need, in q-units, at weight parameter uw; e = 2^W2(n)."""
    adj = raw_at(st, uw) - st['D'] - (st['runs'] + C0) * uw
    need = (e + RES) * uw + TAIL
    return adj - need

def options_explicit():
    return [(kind, jj, o) for jj in range(13) for kind in ('TU', 'UU') for o in (0, 1)]

def runs_at_keys(st):
    """per-threshold RUNS(v) for every group key v (same sweep as runs_max)."""
    ch = {}
    for (lb, _, _), tg in zip(st['items'], st['tags']):
        if tg is None: continue
        ch.setdefault(tg[:2], {})[tg[2]] = lb
    ev = {}
    for d in ch.values():
        prev = None
        for c in sorted(d):
            lb = d[c]
            if prev is None: ev.setdefault(lb, [0, 0])[1] += 1
            elif lb < prev:
                ev.setdefault(lb, [0, 0])[1] += 1; ev.setdefault(prev, [0, 0])[0] += 1
            prev = lb
    evk = sorted(ev); i = 0; cur = 0; out = []
    for k, cf, cu in st['grp']:
        while i < len(evk) and evk[i] <= k:
            cur -= ev[evk[i]][0]; cur += ev[evk[i]][1]; i += 1
        out.append(cur)
    return out

def slack_pv(st, uw, e, RES):
    """per-threshold form of the Cell Lemma (d):  min_v [ v - Mass(v) - (RUNS(v)+C0)u ] - D - need.  (>= slack())"""
    if 'rk' not in st: st['rk'] = runs_at_keys(st)
    best = None
    for (k, cf, cu), r in zip(st['grp'], st['rk']):
        val = k - cf - cu * uw - (r + C0) * uw
        if best is None or val < best: best = val
    return best - st['D'] - (e + RES) * uw - TAIL
