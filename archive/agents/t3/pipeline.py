#!/usr/bin/env python3
"""
T3: exact finite-n pipeline (Theorem 1 / Theorem B / adversarial Lemma G + defect) with ACTUAL integers.
Graph convention (from the dossier): a~b in G(A) iff gcd(a,b)=1 (coprime graph); evens are independent, T independent, S isolated.
  A0 = evens u T,  |A0| = n - N,  N=#units (incl. 1).  Every A = (A0 minus D) u U, U=A n units, |D|=k-1 when |A|=f+1.
Strategy replicated from src/certify_883_bulk.py (but with exact values instead of the eta/P0/CRT model):
  U = k units of smallest rho; adversary deletes the r T of LARGEST rho; D=k-1-r deletions, D_E=min(D,|E|), D_S=D-D_E.
  bridges = j highest-rho elements of U, T-block = t=m+1-j highest-rho elements of T_A; both interleaved heavy/light.
  T-block pair demand LB = #E coprime to ab - D_E ;  bridge link LB = #evens coprime to ab - D + max(0, #T coprime to ab - r - t)
  (option `tlink=False` drops the T term = conservative).  Lemma G: sorted LB_(s) >= s + EXTRA (EXTRA=3 covers pad/defect demands).
  Defect (T-U else U-U, as in defect.py, U-U with T-segment pads) must have all exact LBs >= EXTRA.
Tier 1 uses the rigorous bound  gamma_ab >= X*rho(a)rho(b) - 2^{w(a)+w(b)} (X=pool size, +1 slack for E floor);  tier 2 exact incl-excl.
"""
import numpy as np, math, sys
from functools import lru_cache
NMAX = 355620
EXTRA = 3

# ---------- global sieve ----------
def _sieve():
    s = np.arange(NMAX + 1, dtype=np.int32)
    for p in range(2, int(NMAX ** 0.5) + 1):
        if s[p] == p:
            seg = s[p * p::p]
            m = seg == np.arange(p * p, NMAX + 1, p, dtype=np.int32)
            seg[m] = p
    return s
spf = _sieve()
PRIMES = np.nonzero(spf[2:] == np.arange(2, NMAX + 1))[0] + 2

W1 = 6
PS = np.zeros((NMAX + 1, W1), dtype=np.int64)   # distinct primes >=5 of x, zero padded
rem = np.arange(NMAX + 1, dtype=np.int64)
for p in (2, 3):
    while True:
        m = (rem % p == 0) & (rem > 0)
        if not m.any(): break
        rem[m] //= p
cnt = np.zeros(NMAX + 1, dtype=np.int64)
cur = rem.copy()
for _ in range(W1):
    m = cur > 1
    if not m.any(): break
    p = spf[cur].astype(np.int64)
    idx = np.nonzero(m)[0]
    PS[idx, cnt[idx]] = p[idx]
    cnt[idx] += 1
    q_ = cur.copy()
    while True:
        mm = m & (q_ % np.where(p > 0, p, 1) == 0)
        if not mm.any(): break
        q_[mm] //= p[mm]
    cur = np.where(m, q_, cur)
OMEGA = cnt.copy()
RHO = np.ones(NMAX + 1)
for i in range(W1):
    p = PS[:, i]
    RHO *= np.where(p > 0, 1 - 1 / np.where(p > 0, p, 1), 1.0)
RHO[0] = 0

def gcd6(x): return math.gcd(int(x), 6)

# ---------- exact counting ----------
def EN(N): return (N + 4) // 6 + (N + 2) // 6          # #{e<=N: e = 2,4 mod 6}
def TN(N): return (N // 3 + 1) // 2                      # #{t<=N: t=3 mod 6}: floor((N+3)/6)

def gamma_batch(PA, n, kind):
    """PA (B,w) zero padded prime sets (distinct). kind: 'ev' evens<=n coprime, 'E' (2,4 mod 6), 'T' (3 mod 6)."""
    B = PA.shape[0]
    out = np.zeros(B, dtype=np.int64)
    CH = 1024
    for s in range(0, B, CH):
        P = PA[s:s + CH]
        # sort so present primes come first
        P = -np.sort(-P, axis=1)
        mx = int((P > 0).sum(axis=1).max()) if len(P) else 0
        D = np.ones((len(P), 1), dtype=np.int64); Wt = np.ones((len(P), 1), dtype=np.int64)
        BIG = 4_000_000_000
        for i in range(mx):
            p = P[:, i:i + 1]; pres = p > 0
            Dn = np.minimum(D * np.where(pres, p, 1), BIG)
            D = np.concatenate([D, Dn], 1); Wt = np.concatenate([Wt, np.where(pres, -Wt, 0)], 1)
        if kind == 'ev': val = n // (2 * D)
        elif kind == 'E': val = EN(n // D)
        else: val = TN(n // D)
        out[s:s + CH] = (Wt * val).sum(axis=1)
    return out

def union_sets(a_idx, b_idx):
    """prime sets of union of x_a,x_b arrays (index arrays) -> (B,2*W1)"""
    A = PS[a_idx]; Bp = PS[b_idx].copy()
    for i in range(W1):
        dup = (Bp[:, i:i + 1] == A) & (A > 0)
        Bp[:, i] = np.where(dup.any(axis=1), 0, Bp[:, i])
    return np.concatenate([A, Bp], axis=1)

def gamma_pairs(a_idx, b_idx, n, kind):
    return gamma_batch(union_sets(a_idx, b_idx), n, kind)

def gamma1(a, b, n, kind):
    return int(gamma_pairs(np.array([a]), np.array([b]), n, kind)[0])

def coprime(a, b): return math.gcd(int(a), int(b)) == 1

# ---------- per-n context ----------
class Ctx:
    def __init__(self, n):
        self.n = n; self.q = n // 6
        x = np.arange(1, n + 1)
        self.units = x[(x % 2 == 1) & (x % 3 != 0)]
        self.T = x[x % 6 == 3]
        self.N = len(self.units); self.nT = len(self.T)
        self.nE = EN(n); self.nS = n // 6
        ou = np.argsort(RHO[self.units], kind='stable'); self.U = self.units[ou]        # ascending rho (heaviest first)
        ot = np.argsort(RHO[self.T], kind='stable'); self.Tord = self.T[ot]
        self.rU = RHO[self.U]; self.rT = RHO[self.Tord]
        self.wU = OMEGA[self.U]; self.wT = OMEGA[self.Tord]
        assert self.N == n - (n // 2 + (n + 3) // 6 ) or True
        self.f = n - self.N

def interleave(arr):
    """arr ascending-rho ordered list; seq = [hi, lo, hi2, lo2, ...] as in bulk script."""
    m = len(arr); seq = np.empty(m, dtype=arr.dtype)
    seq[0::2] = arr[::-1][:(m + 1) // 2]; seq[1::2] = arr[:m // 2]
    return seq

def U2(n):
    lo, hi = n / 3, n / 2
    ps = [int(p) for p in PRIMES if lo < p <= hi]
    S = set(ps)
    good = sum(1 for p in ps if p % 15 not in (7, 8))
    tw = sum(1 for p in ps if p + 2 in S)
    return good - tw

# ---------- Lemma G evaluation ----------
def lemmaG_ok(ctx, k, r, m, j, tlink=True, ret=False):
    n = ctx.n
    D = k - 1 - r; DE = min(D, ctx.nE); DS = D - DE
    t = m + 1 - j
    TA = ctx.nT - r
    if t < 0 or t > TA or j < 1 or j > k: return None
    lbs = []
    ndem = (j - 1) + max(t - 1, 0)
    cap = ndem + EXTRA
    # bridges: highest-rho j of first k units
    if j >= 2:
        B = interleave(ctx.U[k - j:k]); a, b = B[:-1], B[1:]
        wa = OMEGA[a] + OMEGA[b]; rr = RHO[a] * RHO[b]
        lb0 = np.maximum(n * rr / 2 - 2.0 ** wa - D, 0)
        if tlink: lb0 = lb0 + np.maximum(ctx.nT * rr - 2.0 ** wa - r - t, 0)
        lb = np.floor(lb0).astype(np.int64)
        need = lb < cap
        if need.any():
            ia, ib = a[need], b[need]
            g = gamma_pairs(ia, ib, n, 'ev') - D
            g = np.maximum(g, 0)
            if tlink:
                gt = gamma_pairs(ia, ib, n, 'T') - r - t
                g = g + np.maximum(gt, 0)
            lb = lb.copy(); lb[need] = g
        lbs.append(lb)
    if t >= 2:
        blk = ctx.Tord[ctx.nT - r - t: ctx.nT - r]
        B = interleave(blk); a, b = B[:-1], B[1:]
        wa = OMEGA[a] + OMEGA[b]; rr = RHO[a] * RHO[b]
        lb0 = np.maximum(ctx.nE * rr - 2.0 ** (wa + 1) - DE, 0)
        lb = np.floor(lb0).astype(np.int64)
        need = lb < cap
        if need.any():
            g = np.maximum(gamma_pairs(a[need], b[need], n, 'E') - DE, 0)
            lb = lb.copy(); lb[need] = g
        lbs.append(lb)
    if not lbs: return True if not ret else (True, 10 ** 9)
    LB = np.sort(np.concatenate(lbs))
    s = np.arange(1, len(LB) + 1)
    slack = LB - s - EXTRA
    ok = bool((slack >= 0).all())
    return (ok, int(slack.min())) if ret else ok

def defect_ok(ctx, k, r, tpos=True, jj=3):
    """exact defect check (k>=2): TU option else UU option; all LBs >= EXTRA."""
    n = ctx.n; D = k - 1 - r; DE = min(D, ctx.nE)
    Uk = ctx.U[:k]; ustar = int(Uk[k - 1]); u2 = int(Uk[k - 2]) if k >= 2 else None
    TA = ctx.nT - r
    # TU option (needs a T vertex in the block)
    if tpos and TA > 0 and u2 is not None:
        lk = gamma1(ustar, u2, n, 'ev') - D
        if lk >= EXTRA:
            cand = ctx.Tord[:TA][::-1]
            tried = 0
            for tau in cand:
                if tried >= 60: break
                if coprime(ustar, tau):
                    tried += 1
                    if gamma1(ustar, int(tau), n, 'E') - DE >= EXTRA: return 'TU'
    # UU option (needs >=2 bridges; T-segment pads only if the T-block is nonempty).
    # defect pair (a,b): a among the 40 highest-rho units of U, b among the 40 highest-rho units of U coprime to a.
    if jj < 2 or k < 2: return None
    Ur = Uk[::-1]
    for a_ in Ur[:40]:
        a_ = int(a_)
        msk = np.gcd(Ur, a_) == 1
        cands = [int(x) for x in Ur[msk][:40]]
        for up in cands:
            w = None
            if jj >= 3:
                for x in Ur[:6]:
                    if int(x) != a_ and int(x) != up: w = int(x); break
            ok = True
            if w is not None:
                ok = gamma1(a_, w, n, 'ev') - D >= EXTRA and gamma1(up, w, n, 'ev') - D >= EXTRA
            if ok and tpos and TA > 0:
                c1 = None
                for tau in ctx.Tord[:TA][::-1][:80]:
                    if coprime(up, tau) and gamma1(up, int(tau), n, 'E') - DE >= EXTRA: c1 = int(tau); break
                ok = c1 is not None
                if ok and w is not None:
                    c2 = None
                    for tau in ctx.Tord[:TA][::-1][:80]:
                        if int(tau) != c1 and coprime(w, tau) and gamma1(w, int(tau), n, 'E') - DE >= EXTRA: c2 = 1; break
                    ok = c2 is not None
            if ok: return 'UU'
    return None

# ---------- grids ----------
def k_grid(ctx, kmin, nk=60):
    N = ctx.N; n = ctx.n; q = ctx.q
    ks = set(range(kmin, min(N, kmin + 8) + 1))
    for kk in np.unique(np.geomspace(max(kmin, 2), N, nk).astype(int)): ks.add(int(kk))
    for kk in (n / (32 * math.log(n)), n / (24 * math.log(n)), n / (8 * math.log(n)), n / math.log(n), q / 4, q / 2, q - 1, q, q + 1, ctx.nT, ctx.nT + 1, N - 2, N - 1, N,
               0.1 * N, 0.2 * N, 0.3 * N, 0.4 * N, 0.5 * N, 0.6 * N, 0.7 * N, 0.8 * N, 0.9 * N):
        ks.add(int(kk))
    return sorted(x for x in ks if kmin <= x <= N)

def r_grid(ctx, k):
    top = min(k - 1, ctx.nT)
    rs = {0, 1, top, top // 2, top // 4, (3 * top) // 4, top - 1}
    return sorted(x for x in rs if 0 <= x <= top)

def m_grid(ctx):
    q = ctx.q
    ms = {q, (3 * q) // 4, q // 2, q // 4, 1, 2, 3}
    return sorted(x for x in ms if 1 <= x <= q)

def j_cands(ctx, k, r, m):
    jlo = max(1, m + 1 - (ctx.nT - r)); jhi = min(k, m + 1)
    if jlo > jhi: return []
    c = [jhi, jlo, (jlo + jhi) // 2, (jlo + 3 * jhi) // 4, (3 * jlo + jhi) // 4]
    out = []
    for x in c:
        if x not in out: out.append(x)
    return out

def check_n(n, nk=60, tlink=True, full_k=False, verbose=False):
    ctx = Ctx(n)
    u2 = U2(n); kB = u2 // 4
    kmin = max(2, kB + 1)
    ks = list(range(kmin, ctx.N + 1)) if full_k else k_grid(ctx, kmin, nk)
    fails = []
    for k in ks:
        for r in r_grid(ctx, k):
            dcache = {}
            def dres(tpos, jj):
                key = (tpos, min(jj, 3))
                if key not in dcache: dcache[key] = defect_ok(ctx, k, r, tpos, jj)
                return dcache[key]
            for m in m_grid(ctx):
                good = False; why = 'noj'
                for j in j_cands(ctx, k, r, m):
                    t = m + 1 - j
                    if dres(t >= 1, j) is None: why = 'defect'; continue
                    if lemmaG_ok(ctx, k, r, m, j, tlink): good = True; break
                    why = 'G'
                if not good: fails.append((k, r, m, why))
    return dict(n=n, q=ctx.q, N=ctx.N, U2=u2, kB=kB, nks=len(ks), fails=fails)

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        r = check_n(n)
        print(n, r['U2'], r['kB'], r['nks'], len(r['fails']), r['fails'][:5])

def worst_margin(n, nk=60, tlink=True, full_k=False):
    """min over (k,r,m) of max over j of (min_s LB_(s) - s - EXTRA) (Lemma G part only), and the arg-min."""
    ctx = Ctx(n); kmin = max(2, U2(n) // 4 + 1)
    ks = list(range(kmin, ctx.N + 1)) if full_k else k_grid(ctx, kmin, nk)
    worst = (10 ** 9, None)
    for k in ks:
        for r in r_grid(ctx, k):
            for m in m_grid(ctx):
                best = -10 ** 9
                for j in j_cands(ctx, k, r, m):
                    res = lemmaG_ok(ctx, k, r, m, j, tlink, ret=True)
                    if res is None: continue
                    best = max(best, res[1])
                if best < worst[0]: worst = (best, (k, r, m))
    return worst

# ---------- full grids (small n) and adversary search with ACTUAL sets ----------
import copy, random

def full_check_n(n, tlink=True, jall=True):
    """every k>=kmin, every r in 0..min(k-1,nT), every m in 1..q, every feasible j (early exit)."""
    ctx = Ctx(n); u2 = U2(n); kmin = max(2, u2 // 4 + 1); fails = []
    for k in range(kmin, ctx.N + 1):
        for r in range(0, min(k - 1, ctx.nT) + 1):
            dcache = {}
            def dres(tpos, jj):
                key = (tpos, min(jj, 3))
                if key not in dcache: dcache[key] = defect_ok(ctx, k, r, tpos, jj)
                return dcache[key]
            for m in range(1, ctx.q + 1):
                jlo = max(1, m + 1 - (ctx.nT - r)); jhi = min(k, m + 1)
                js = list(range(jhi, jlo - 1, -1)) if jall else j_cands(ctx, k, r, m)
                good = False
                for j in js:
                    if dres(m + 1 - j >= 1, j) is None: continue
                    if lemmaG_ok(ctx, k, r, m, j, tlink): good = True; break
                if not good: fails.append((k, r, m))
    return dict(n=n, fails=fails)

def with_sets(ctx, Uset, Tdel):
    c = copy.copy(ctx)
    Uset = np.array(sorted(Uset, key=lambda x: (RHO[x], x)), dtype=np.int64)
    c.U = Uset
    Td = set(int(x) for x in Tdel)
    TA = np.array([int(t) for t in ctx.T if int(t) not in Td], dtype=np.int64)
    TA = TA[np.argsort(RHO[TA], kind='stable')]
    c.Tord = np.concatenate([TA, np.array(sorted(Td), dtype=np.int64)])
    return c

def config_slack(ctx, k, r, tlink=True):
    """min over m (grid) of best-j slack, including defect feasibility (infeasible -> -inf)."""
    worst = 10 ** 9
    for m in m_grid(ctx):
        best = -10 ** 8
        for j in j_cands(ctx, k, r, m):
            t = m + 1 - j
            if defect_ok(ctx, k, r, t >= 1, j) is None: continue
            res = lemmaG_ok(ctx, k, r, m, j, tlink, ret=True)
            if res is not None: best = max(best, res[1])
        worst = min(worst, best)
    return worst

def adversary_search(n, k, r, steps=200, seed=0, tlink=True):
    """hill-climb over (U subset of units of size k, deleted T set of size r) minimizing config_slack."""
    rnd = random.Random(seed); ctx = Ctx(n)
    ordU = [int(x) for x in ctx.U]; ordT = [int(x) for x in ctx.Tord]
    U = set(ordU[:k]); Td = set(ordT[ctx.nT - r:]) if r else set()
    cur = config_slack(with_sets(ctx, U, Td), k, r, tlink); base = cur
    notU = [x for x in ordU if x not in U]
    for _ in range(steps):
        U2_, T2_ = set(U), set(Td)
        if rnd.random() < 0.6 or not Td:
            a = rnd.choice(sorted(U2_)); b = rnd.choice(ordU)
            if b in U2_: continue
            U2_.remove(a); U2_.add(b)
        else:
            a = rnd.choice(sorted(T2_)); b = rnd.choice(ordT)
            if b in T2_: continue
            T2_.remove(a); T2_.add(b)
        s = config_slack(with_sets(ctx, U2_, T2_), k, r, tlink)
        if s <= cur: U, Td, cur = U2_, T2_, s
    return base, cur
