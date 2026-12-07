#!/usr/bin/env python3
"""M1: generalisation of agents/p1/p1core.py (P1's exact box certificate) in which

  (1) the model distribution of socket values is pluggable.  Besides P1's CRT/Rankin model ('crt') we provide the
      INTERVAL-EXACT model ('iv'): for an interval of n in [N1, N2] the model CDF (in q-units) is
            F(y) = #{x <= N2 in the class : rho(x) <= y} / q1 ,   q1 = N1/6,
      which dominates the true CDF F_n(y) = #{x <= n : rho(x) <= y}/(n/6) for EVERY n in [N1, N2]
      (numerator monotone in n, denominator >= q1).  Socket values are the TRUE rho (no eta-factor, no CRT atom,
      no Rankin atom: Z1 u Z2 is empty / irrelevant because cert := rho exactly, and rho >= 1/2 for n < P7).
  (2) boxes are arbitrary rectangles (kl, kh) x (rl, rh) x (0, muh]  (P1: fixed side 1/20),
  (3) all O(1) constants (e, RES, C0, THR, tau) are parameters.

Everything is exact (Fraction / int).  The Hall-list builders are transcribed line by line from p1core.py
(build_explicit, the S2 tight-option rule, the Cell-Lemma hypothesis N >= M, per-threshold RUNS)."""
import itertools, math
from fractions import Fraction as F
from bisect import bisect_left, bisect_right

# ---------------------------------------------------------------- arithmetic helpers
PRIMES_GE5 = [p for p in range(5, 400) if all(p % d for d in range(2, int(p ** .5) + 1))]

def W2(n):
    """max |P1|+|P2| over disjoint sets of primes >= 5 with prod P1 <= n, prod P2 <= n."""
    ps = [p for p in PRIMES_GE5 if p <= n][:16]; best = 0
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
    for p in PRIMES_GE5:
        if pr * p <= n: pr *= p; w += 1
        else: break
    return w

def rho_table(N):
    """exact rho(x) = prod_{p | x, p >= 5} (1 - 1/p) for 1 <= x <= N, as (num, den) integer pairs."""
    num = [1] * (N + 1); den = [1] * (N + 1)
    sieve = bytearray([1]) * (N + 1)
    for p in range(2, N + 1):
        if sieve[p]:
            for k in range(p * p, N + 1, p): sieve[k] = 0
            if p >= 5:
                for k in range(p, N + 1, p): num[k] *= p - 1; den[k] *= p
    return num, den

def iseq(x):
    m = len(x)
    if m == 0: return []
    s = [None] * m; s[0::2] = x[::-1][:(m + 1) // 2]; s[1::2] = x[:m // 2]; return s
def pos0(x): return x if x > 0 else F(0)

# ---------------------------------------------------------------- distributions
class IntervalDist:
    """Exact sorted value lists of units (gcd(x,6)=1) and of T (x = 3 mod 6), x <= N2, with q1 = N1/6.
    Q(s) = min{ y : F(y) >= s } = v_{max(1, ceil(s q1))} (1-based), capped at the largest value."""
    def __init__(self, N1, N2, tab=None):
        self.N1 = N1; self.N2 = N2; self.q1 = F(N1, 6)
        num, den = tab if tab is not None else rho_table(N2)
        U = sorted(F(num[x], den[x]) for x in range(1, N2 + 1) if x % 2 and x % 3)
        T = sorted(F(num[x], den[x]) for x in range(3, N2 + 1, 6))
        self.vals = {'U': U, 'T': T}
    def Q(self, fam, s):
        v = self.vals[fam]
        if s <= 0: return v[0]
        i = math.ceil(s * self.q1)
        return v[min(max(i, 1), len(v)) - 1]
    def Fm(self, fam, y):
        """model mass (q-units) of values < y"""
        return F(bisect_left(self.vals[fam], y)) / self.q1

def count_class(fam, n):
    """N_U(n) = #{x <= n : gcd(x,6) = 1},  N_T(n) = #{x <= n : x = 3 mod 6}"""
    if fam == 'U': return (n // 6) * 2 + (1 if n % 6 >= 1 else 0) + (1 if n % 6 >= 5 else 0)
    return (n + 3) // 6

class TwoSidedDist:
    """Interval-exact model for n in [N1, N2] using BOTH monotonicities of order statistics:
         (B) the R-th smallest of X cap [1,n] is >= the R-th smallest of X cap [1,N2]      (superset),
         (T) the i-th largest of X cap [1,n]  is >= the i-th largest of X cap [1,N1]       (subset).
    A model position s (q(n)-units) means: rank R >= s*q(n) (Lemma C convention of P1).  Then
         (B) gives  value >= v2[ceil(s*q1)]                    (since s*q(n) >= s*q1),
         (T) gives  value >= v1[N_X(N1) + 1 - i]  with  i = N_X(n) + 1 - R <= floor((c_X - s) q2 + 1 + th_X),
    where N_X(n) <= c_X q(n) + th_X  (c_U = 2, th_U = 2/3;  c_T = 1, th_T = 1/2) and q(n) <= q2 (needs c_X >= s).
    Q(s) := max of the two.  Fm(y) (mass of values < y, q(n)-units) := min( cnt_N2(<y)/q1 ,
    (cnt_N1(<y) + N_X(N2) - N_X(N1)) / q1 ), both upper bounds for cnt_n(<y)/q(n)."""
    C_X = {'U': (2, F(2, 3)), 'T': (1, F(1, 2))}
    def __init__(self, N1, N2, tab=None):
        self.N1 = N1; self.N2 = N2; self.q1 = F(N1, 6); self.q2 = F(N2, 6)
        num, den = tab if tab is not None else rho_table(N2)
        self.v2 = {}; self.v1 = {}
        for fam, sel in (('U', lambda x: x % 2 and x % 3), ('T', lambda x: x % 6 == 3)):
            a2 = sorted(F(num[x], den[x]) for x in range(1, N2 + 1) if sel(x))
            a1 = sorted(F(num[x], den[x]) for x in range(1, N1 + 1) if sel(x))
            assert len(a2) == count_class(fam, N2) and len(a1) == count_class(fam, N1)
            self.v2[fam] = a2; self.v1[fam] = a1
        self.vals = self.v2
        self._cache = {}
    def Q(self, fam, s):
        key = (fam, s)
        r = self._cache.get(key)
        if r is not None: return r
        v2 = self.v2[fam]; v1 = self.v1[fam]
        if s <= 0: b = v2[0]
        else: b = v2[min(max(math.ceil(s * self.q1), 1), len(v2)) - 1]
        c, th = self.C_X[fam]
        imax = math.floor((c - s) * (self.q2 if s <= c else self.q1) + 1 + th)
        if imax <= 0: t = v1[-1]                      # no real element can have this rank (vacuous)
        else:
            idx = len(v1) + 1 - imax
            t = v1[idx - 1] if idx >= 1 else v2[0]    # i-th largest of the N1-list does not exist: (T) is void
        r = max(b, t); self._cache[key] = r
        return r
    def Fm(self, fam, y):
        c2 = bisect_left(self.v2[fam], y); c1 = bisect_left(self.v1[fam], y)
        dN = len(self.v2[fam]) - len(self.v1[fam])
        return F(min(c2, c1 + dN)) / self.q1

class CRTDist:
    """P1's model: values max(1/2, 9/10 rho_31(S)), CRT atoms 533/q (U), 799/q (T) plus 6 eps at value 1/2."""
    PR = [5, 7, 11, 13, 17, 19, 23, 29, 31]
    def __init__(self, u, eps=F(61, 10**7), eta=F(1, 10), cU=533, cT=799):
        Mp = 1
        for p in self.PR: Mp *= p
        sig = {}
        for bits in itertools.product((0, 1), repeat=len(self.PR)):
            dn = 1; rn = 1
            for p, b in zip(self.PR, bits):
                dn *= 1 if b else p - 1; rn *= (p - 1) if b else p
            v = max(F(1, 2), (1 - eta) * F(rn, Mp)); sig[v] = sig.get(v, 0) + F(dn, Mp)
        self.VALS = sorted(sig); self.V = [F(1, 2)] + self.VALS
        def cum(total):
            S = [F(0)]; acc = F(0)
            for v in self.VALS: acc += total * sig[v]; S.append(acc)
            return S
        self.S = {'U': cum(2), 'T': cum(1)}
        self.a = {'U': 6 * eps + cU * u, 'T': 6 * eps + cT * u}
    def Q(self, fam, s):
        S = self.S[fam]; a = self.a[fam]
        return self.V[min(bisect_left(S, s - a), len(self.V) - 1)]
    def Fm(self, fam, y):
        S = self.S[fam]; a = self.a[fam]
        i = bisect_left(self.V, y); return F(0) if i == 0 else a + S[i - 1]

# ---------------------------------------------------------------- context
X_GRID = [F(1, 2) + F(i, 100) for i in range(51)]

class Ctx:
    def __init__(self, dist, u, M, THRcoef, nmin_extra=2):
        self.d = dist; self.u = F(u); self.M = M
        self.W1 = self.u; self.SH = 4 * self.u; self.THR = F(THRcoef) * self.u
        self.NMIN = (M + nmin_extra) * self.u
    def Q(self, fam, s): return self.d.Q(fam, s)
    def Fm(self, fam, y): return self.d.Fm(fam, y)
    def cells(self, fam, lo, hi):
        if hi <= lo: return [], F(0)
        w = (hi - lo) / self.M
        return [self.d.Q(fam, lo + w * i) for i in range(self.M)], w
    def xy(self, kl, rh):
        rs = self.Q('U', kl)
        okx = [x for x in X_GRID if (rs - self.Fm('T', x)) - rh > self.THR]
        oky = [y for y in X_GRID if kl - self.Fm('U', y) - 2 * (1 - rs) > self.THR]
        return rs, (max(okx) if okx else None), (max(oky) if oky else None)

# ---------------------------------------------------------------- boxes
def boxpar_gen(kl, kh, rl, rh, muh):
    """generalised p1core.boxpar for the box [kl,kh] x [rl,rh] x (.., muh]"""
    rh = min(rh, kh, F(1)); d = kh - rl
    dE = min(d, F(2)); dS = min(d - dE, F(1))
    jlo = max(F(0), muh - (1 - rh)); jhi = min(kl, muh)
    return kl, rh, dE, dS, muh, jlo, jhi

def build_explicit(ctx, bp, kind, jj, orient, ngrid=12):
    """transcription of p1core.build_explicit with box parameters bp = boxpar_gen(...)"""
    kl, rh, dE, dS, muh, jlo, jhi = bp
    if jhi < jlo: return None
    j = jlo + (jhi - jlo) * F(jj, ngrid); t = muh - j; u = ctx.u; M = ctx.M
    if t > 1 - rh or t < 0: return None
    if t >= 2 * u and t >= 1 - rh - 2 * u and (F(3, 4) - dE - dS) < F(1, 5): return None
    if j >= kl - 2 * u and (F(1, 2) - dE) < F(1, 5): return None
    if kind == 'UU' and j < 2 * u: return None
    if kind == 'TU' and j < ctx.W1: return None
    rs, x, y = ctx.xy(kl, rh)
    p = x if kind == 'TU' else y
    if p is None: return None
    nb = j if j >= 3 * ctx.W1 else F(0)
    if nb > 0 and nb < ctx.NMIN: return None
    if t > 0 and t < ctx.NMIN: return None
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

def compress(st):
    g = {}
    for lb, wf, wu in st['items']:
        a = g.get(lb)
        if a is None: g[lb] = [wf, wu]
        else: a[0] += wf; a[1] += wu
    keys = sorted(g); cf = F(0); cu = 0; out = []
    for k in keys:
        cf += g[k][0]; cu += g[k][1]; out.append((k, cf, cu))
    st['grp'] = out
    return st

def runs_at_keys(st):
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

def slack_pv(st, uw, e, RES, C0=6, tau=F(0)):
    """P1's certified slack G_pv (q-units): min_v [v - Mass(v) - (RUNS(v)+C0) u] - D - (e+RES) u - tau"""
    rk = runs_at_keys(st); best = None
    for (k, cf, cu), r in zip(st['grp'], rk):
        val = k - cf - cu * uw - (r + C0) * uw
        if best is None or val < best: best = val
    return best - st['D'] - (e + RES) * uw - tau

def options_explicit(ngrid=12):
    return [(kind, jj, o) for jj in range(ngrid + 1) for kind in ('TU', 'UU') for o in (0, 1)]

def best_option(ctxs, bp, uw, e, RES, C0=6, tau=F(0), ngrid=12, want_detail=False):
    """max over options (and over the per-box cell numbers in ctxs, tried in order) of G_pv; None if no option."""
    best = None
    for ctx in ctxs:
        for opt in options_explicit(ngrid):
            st = build_explicit(ctx, bp, *opt, ngrid=ngrid)
            if st is None: continue
            compress(st)
            g = slack_pv(st, uw, e, RES, C0, tau)
            if best is None or g > best[0]: best = (g, opt, ctx.M, st if want_detail else None)
        if best is not None: break
    return best

# ---------------------------------------------------------------- explicit model with prescribed windows
def build_windows(ctxb, ctxt, rs, p, kind, orient, bwin, twin, dE, dS, uut0=False):
    """Same Hall list as build_explicit, but with PRESCRIBED cell windows (q-units, positions as in P1):
         bridge window bwin = (lo, hi) for the j-1 non-u* bridges (None: j = 1, only u*),
         T window twin = (lo, hi) for the block minus its forced end (None: t = 0),
    socket rs for u*, p for the defect partner (x for TU, y for UU).  Links get LB 3cc' - dE - dS (the T-link term
    (cc' - rho_T - t)^+ is dropped, which is conservative), connectors/pads 2cc' - dE.  Used by the strip
    certificate, where the windows are chosen so large that EVERY real bridge/block is a top sub-window."""
    bx, bw = ctxb.cells('U', *bwin) if bwin else ([], F(0))
    nb = (bwin[1] - bwin[0]) if bwin else F(0)
    if len(bx) >= 2: bpath = [rs] + iseq(bx[:-1]) + [bx[-1]]; bend = bx[-1]
    elif len(bx) == 1: bpath = [rs, bx[0]]; bend = bx[0]
    else: bpath = [rs]; bend = rs
    if uut0: bpath = [p] + iseq(bx) + [rs]; bend = None
    items = []; tags = []
    if len(bpath) > 1:
        pp = [bpath[i] * bpath[i + 1] for i in range(len(bpath) - 1)]
        L = len(pp)
        for i, pr in enumerate(pp):
            lb = pos0(3 * pr - dE - dS)
            end = (i == 0) or (i == L - 1 and L > 1)
            if end or bw == 0: items.append((lb, F(0), 1))
            else: items.append((lb, bw, 0))
            tags.append((0, (i - 1) % 2, (i - 1) // 2) if 1 <= i <= L - 2 else None)
    tl = F(0)
    if twin and not uut0:
        tx, tw = ctxt.cells('T', *twin); tl = twin[1] - twin[0]
        s0 = iseq(tx); s1 = s0[::-1] if orient else s0
        seq = [p] + s1 + [bend]
        pe = [seq[i] * seq[i + 1] for i in range(len(seq) - 1)]; L = len(pe); Ls = len(s0)
        for i, pr in enumerate(pe):
            lb = 2 * pr - dE
            if i == 0 or i == L - 1: items.append((lb, F(0), 1)); tags.append(None)
            else:
                items.append((lb, tw, 0)); ii = i - 1
                if orient: ii = (Ls - 2) - ii
                tags.append((1, ii % 2, ii // 2))
    D = (nb / ctxb.M if uut0 else 2 * nb / ctxb.M) + tl / ctxt.M
    return dict(items=items, tags=tags, D=D)

def build_tonly(ctx, twin, dE):
    """bulk-shape T-only interleave list on the window twin (small-kappa certificate base list)."""
    tx, tw = ctx.cells('T', *twin)
    items = []; tags = []
    s = iseq(tx)
    for i in range(len(s) - 1):
        pr = s[i] * s[i + 1]; items.append((2 * pr - dE, tw, 0)); tags.append((1, i % 2, i // 2))
    return dict(items=items, tags=tags, D=(twin[1] - twin[0]) / ctx.M)
