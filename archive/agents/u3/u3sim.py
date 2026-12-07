#!/usr/bin/env python3
"""U3: integer-level stress test of the Cell Lemma allowance (independent re-derivation).

For a box, an option of P1's explicit-defect / bulk model (p1core.build_explicit / build_bulk) and M cells, we build
REAL paths with the same shape, at the integer level:
  bridge window (explicit, not UU t=0):  [u*] + IL(z_1..z_{N-1}) + [z_N]      (z sorted ascending)
  bridge window (UU, t=0):               [u'] + IL(z_1..z_N) + [u*]
  T window:                              [tau or u'] + IL(w_1..w_N) (reversed if orient) + [bridge end]
  bulk:                                  IL(bridge window) and IL(T window), interior pairs only
Real values:
  'ext'  : extremal list allowed by the hypothesis  z_r >= g(len - (N-r)/q),  g(s) = Q(lo+s) (model quantile,
           CRT atom included) -- with equality (the worst case, since every count is monotone in every z_r).
  'pert' : extremal list with random upward perturbations (z_r = g(s_r + delta_r), delta_r >= 0).
  'real' : true certified values cert(x) of units / T-elements of [n] (exact sieve), placed at the ranks the
           domination theorem assigns (k = ceil(kl q) lowest units; r = floor(rh q) highest T deleted; shift 4).
Real LB of a pair = model LB function at the real product (q-units); count(v) = #real pairs with LB <= v.
Checked for every threshold v (union of real LB values and model keys):
     count(v) <= q*(Mass(v) + D) + RUNS(v) + E
with E = 1 (explicit) / 2 (bulk) (U3's derived constant) and reported also the minimal constant actually needed:
     need(v) = count(v) - q*(Mass(v)+D) - RUNS(v).
"""
import sys, random, math, json, itertools
from fractions import Fraction as F
from bisect import bisect_right, bisect_left
sys.path.insert(0, '/home/user/erdos883/agents/p1')
import p1core as C

def pos0(x): return x if x > 0 else F(0)
IL = C.iseq

# ---------------------------------------------------------------- exact certified values from a sieve
def cert_lists(n):
    spf = list(range(n + 1))
    for p in range(2, int(n ** 0.5) + 1):
        if spf[p] == p:
            for m in range(p * p, n + 1, p):
                if spf[m] == m: spf[m] = p
    P31 = set(C.PR)
    U = []; T = []
    for x in range(1, n + 1):
        r6 = x % 6
        if r6 not in (1, 5, 3): continue
        y = x; ps = set()
        while y > 1:
            p = spf[y]; ps.add(p); y //= p
        rho = F(1); rs = F(1); h = F(1)
        for p in ps:
            if p < 5: continue
            rho *= F(p - 1, p)
            if p in P31: rs *= F(p - 1, p)
            else: h *= F(p - 1, p)
        if rho < F(1, 2) or h < F(9, 10): c = F(1, 2)
        else: c = max(F(1, 2), F(9, 10) * rs)
        (U if r6 != 3 else T).append(c)
    U.sort(); T.sort()
    return U, T

# ---------------------------------------------------------------- model RUNS(v) at arbitrary v
def runs_events(st):
    ch = {}
    for (lb, _, _), tg in zip(st['items'], st['tags']):
        if tg is None: continue
        ch.setdefault(tg[:2], {})[tg[2]] = lb
    starts = []; ends = []
    for d in ch.values():
        prev = None
        for c in sorted(d):
            lb = d[c]
            if prev is None: starts.append(lb)
            elif lb < prev: starts.append(lb); ends.append(prev)
            prev = lb
    starts.sort(); ends.sort()
    return starts, ends

def check(st, real_pairs_lb, q, u, E):
    """returns (max violation with E, max need, max need without D, max need without RUNS)."""
    grp = st['grp']; keys = [k for k, _, _ in grp]
    starts, ends = runs_events(st)
    R = sorted(real_pairs_lb)
    vs = sorted(set(R) | set(keys))
    best = None; bnd = None; bnr = None
    for v in vs:
        cnt = bisect_right(R, v)
        i = bisect_right(keys, v)
        mass = F(0) if i == 0 else grp[i - 1][1] + grp[i - 1][2] * u
        runs = bisect_right(starts, v) - bisect_right(ends, v)
        need = cnt - q * (mass + st['D']) - runs
        nd = cnt - q * mass - runs
        nr = cnt - q * (mass + st['D'])
        if best is None or need > best: best = need
        if bnd is None or nd > bnd: bnd = nd
        if bnr is None or nr > bnr: bnr = nr
    return best - E, best, bnd, bnr

# ---------------------------------------------------------------- real lists
class Real:
    def __init__(self, ctx, q, mode, rng, dN, n, data):
        self.ctx = ctx; self.q = q; self.mode = mode; self.rng = rng; self.dN = dN; self.data = data
    def window(self, fam, lo, ln, kind_rank=None):
        """sorted real values of a window [lo, lo+ln] (q-units)."""
        q = self.q; Nmax = math.floor(ln * q) + 1
        N = max(2, Nmax - self.dN)
        if self.mode in ('ext', 'pert'):
            out = []
            for r in range(1, N + 1):
                s = ln - F(N - r) / q
                if self.mode == 'pert' and self.rng.random() < 0.3:
                    s = s + F(self.rng.randint(0, 3 * N), 2 * N) * ln / 50
                out.append(self.ctx.Q(fam, lo + s))
            out.sort(); return out
        # real sieve data: top rank of window = kind_rank (1-indexed rank in ascending cert order)
        L = self.data[0] if fam == 'U' else self.data[1]
        top = kind_rank
        vals = [L[top - N + r - 1] for r in range(1, N + 1)]
        # hypothesis check z_r >= g(s_r)
        bad = sum(1 for r, z in enumerate(vals, 1) if z < self.ctx.Q(fam, lo + ln - F(N - r) / q))
        self.badhyp = getattr(self, 'badhyp', 0) + bad
        return vals

def real_explicit(st, ctx, box, kind, orient, R):
    kl, rh, dE, dS, muh, jlo, jhi = C.boxpar(box)
    q = R.q; u = ctx.u; nb = st['nb']; t = st['t']; rs = st['rs']; x = st['x']; y = st['y']
    k = math.ceil(kl * q)
    LBs = []
    uut0 = (kind == 'UU' and t == 0)
    if nb > 0:
        z = R.window('U', kl - ctx.SH - nb, nb, kind_rank=k - 4)
    else: z = []
    if uut0: bpath = [y] + IL(z) + [rs]; bend = None
    elif len(z) >= 2: bpath = [rs] + IL(z[:-1]) + [z[-1]]; bend = z[-1]
    elif len(z) == 1: bpath = [rs, z[0]]; bend = z[0]
    else: bpath = [rs]; bend = rs
    for i in range(len(bpath) - 1):
        p = bpath[i] * bpath[i + 1]; LBs.append(pos0(3 * p - dE - dS) + pos0(p - rh - t))
    if t > 0:
        NT = len(R.data[1]) if R.data else None
        rdel = math.floor(rh * q)
        w = R.window('T', 1 - rh - t - ctx.SH, t, kind_rank=(NT - rdel - 4) if NT else None)
        s0 = IL(w); s1 = s0[::-1] if orient else s0
        seq = [x if kind == 'TU' else y] + s1 + [bend]
        for i in range(len(seq) - 1):
            LBs.append(2 * seq[i] * seq[i + 1] - dE)
    return LBs

def real_bulk(st, ctx, box, R):
    kl, rh, dE, dS, muh, jlo, jhi = C.boxpar(box)
    q = R.q; j = st['j']; t = st['t']; LBs = []
    k = math.ceil(kl * q)
    if j > 0:
        z = R.window('U', kl - j, j, kind_rank=k)
        s = IL(z)
        for i in range(len(s) - 1):
            p = s[i] * s[i + 1]; LBs.append(pos0(3 * p - dE - dS) + pos0(p - rh - t))
    if t > 0:
        NT = len(R.data[1]) if R.data else None
        w = R.window('T', 1 - rh - t, t, kind_rank=(NT - math.floor(rh * q)) if NT else None)
        s = IL(w)
        for i in range(len(s) - 1): LBs.append(2 * s[i] * s[i + 1] - dE)
    return LBs

# ---------------------------------------------------------------- driver
def pick_boxes(nbox=30, seed=883):
    d = json.load(open('/home/user/erdos883/agents/p1/out/full_81578_M400.json'))['per']
    ok = [(b, r) for b, r in d.items() if r[0] == 'ok']
    byg = sorted(ok, key=lambda br: F(br[1][1][0]))
    sel = [b for b, _ in byg[:6]]                              # binding + 5 worst explicit
    byr = sorted(ok, key=lambda br: -br[1][1][2])
    for b, _ in byr:
        if len(sel) >= 12: break
        if b not in sel: sel.append(b)                         # largest RUNS
    rng = random.Random(seed)
    rest = [b for b, _ in ok if b not in sel]
    sel += rng.sample(rest, nbox - len(sel))
    out = []
    for b in sel:
        r = d[b]; box = tuple(F(z) for z in b.split(','))
        out.append((b, box, tuple(r[1][3]), r[2][3]))
    return out

def task(args):
    n, M, bkey, box, bestopt, bestbulk, modes, seed = args
    u = F(6, n); q = F(n, 6)
    ctx = C.Ctx(u, M, THRcoef=2 ** max(5, C.Wn(n)) + 2)
    rng = random.Random(seed)
    opts = [('E',) + tuple(bestopt)]
    allE = C.options_explicit(); rng.shuffle(allE)
    for o in allE:
        if len(opts) >= 3: break
        if ('E',) + o not in opts and C.build_explicit(ctx, box, *o) is not None: opts.append(('E',) + o)
    opts.append(('B', bestbulk))
    data = DATA.get(n)
    res = []
    for o in opts:
        st = C.build_explicit(ctx, box, *o[1:]) if o[0] == 'E' else C.build_bulk(ctx, box, o[1])
        if st is None: res.append((bkey, M, n, o, None)); continue
        C.compress(st)
        E = 1 if o[0] == 'E' else 2
        for mode, dN in modes:
            if mode == 'real' and data is None: continue
            R = Real(ctx, q, mode, rng, dN, n, data)
            L = real_explicit(st, ctx, box, o[1], o[3], R) if o[0] == 'E' else real_bulk(st, ctx, box, R)
            viol, need, nd, nr = check(st, L, q, u, E)
            res.append((bkey, M, n, o, mode, dN, float(viol), float(need), float(nd), float(nr),
                        getattr(R, 'badhyp', 0), st['runs'], len(L)))
    return res

DATA = {}
if __name__ == '__main__':
    from multiprocessing import Pool
    ns = [int(z) for z in sys.argv[1].split(',')]; Ms = [int(z) for z in sys.argv[2].split(',')]
    nbox = int(sys.argv[3]); outf = sys.argv[4]; np_ = int(sys.argv[5]) if len(sys.argv) > 5 else 3
    userreal = '--real' in sys.argv
    if userreal:
        for n in ns: DATA[n] = cert_lists(n)
    boxes = pick_boxes(nbox)
    modes = [('ext', 0), ('ext', 1), ('ext', 7), ('pert', 0), ('pert', 3)] + ([('real', 0)] if userreal else [])
    tasks = [(n, M, b, box, bo, bb, modes, hash((n, M, b)) & 0xffff) for n in ns for M in Ms for (b, box, bo, bb) in boxes]
    out = []
    with Pool(np_) as P:
        for r in P.imap_unordered(task, tasks):
            out.extend(r)
            for x in r:
                if x[4] is not None and x[6] > -0.5: print('VIOL?', x, flush=True)
    json.dump([list(map(str, x)) for x in out], open(outf, 'w'))
    rows = [x for x in out if x[4] is not None]
    print('rows', len(rows), 'skipped options', len(out) - len(rows))
    for fam in ('E', 'B'):
        rr = [x for x in rows if x[3][0] == fam]
        if not rr: continue
        mv = max(rr, key=lambda x: x[6]); mn = max(rr, key=lambda x: x[7])
        print(fam, 'max violation (need-E):', mv[6], mv[:6], '| max need:', mn[7],
              '| max need w/o D:', max(x[8] for x in rr), '| max need w/o RUNS:', max(x[9] for x in rr),
              '| hyp failures (real):', sum(x[10] for x in rr))
