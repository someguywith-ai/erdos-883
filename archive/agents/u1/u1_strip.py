#!/usr/bin/env python3
"""U1: independent exact (Fraction) implementation of the strip inequality (O3 PROOFS.md Part A),
written from the text of the proof (not from strip_o3.py).

  python3 u1_strip.py ineq n [n ...]     full check (A.6) + Lemma A.4 at n
  python3 u1_strip.py scan lo hi         every n in [lo,hi]: slack of first inequality (demands)
  python3 u1_strip.py boxes              enumerate strip boxes (jhi0 < jlo0) and check the cover
"""
import sys, itertools
from fractions import Fraction as Fr
from functools import lru_cache

HALF = Fr(1, 2)
PRIMES31 = [5, 7, 11, 13, 17, 19, 23, 29, 31]
EPS_TOT = Fr(61, 10**7)
C_U, C_T = 533, 799
G = Fr(1, 200)
H = Fr(1, 20)
TAU = Fr(34831, 10**9)      # 24 * eps_2, eps_2 = 1.4513e-6
S_O = 10

# ---- signature distribution (density among units / among odd parts of T) ----
def cert_distribution():
    dist = {}
    for S in itertools.product((False, True), repeat=len(PRIMES31)):
        dens = Fr(1); r31 = Fr(1)
        for p, inS in zip(PRIMES31, S):
            if inS:
                dens /= p; r31 *= Fr(p - 1, p)
            else:
                dens *= Fr(p - 1, p)
        v = max(HALF, Fr(9, 10) * r31)
        dist[v] = dist.get(v, 0) + dens
    assert sum(dist.values()) == 1
    return sorted(dist.items())
DIST = cert_distribution()

class Pop:
    """cumulative F(y) = atom*[y>=1/2] + mass*sum_{v<=y} d(v); quantile Q = left inverse."""
    def __init__(self, mass, atom):
        self.vals = []; self.cum = []
        acc = Fr(atom)
        for v, d in DIST:
            acc += mass * d
            self.vals.append(v); self.cum.append(acc)
        if self.vals[0] != HALF:          # atom alone at 1/2
            self.vals.insert(0, HALF); self.cum.insert(0, Fr(atom))
    def Q(self, s):
        # min{ v : F(v) >= s }, s > 0
        lo, hi = 0, len(self.cum) - 1
        if s > self.cum[-1]: raise ValueError("s beyond population")
        while lo < hi:
            mid = (lo + hi) // 2
            if self.cum[mid] >= s: hi = mid
            else: lo = mid + 1
        return self.vals[lo]
    def jumps(self):
        return len(self.vals) - 1

def phi_pieces(P, W, mult):
    """pieces (value, weight) of mult*Q(s)Q(W-s) on (0, W/2], weight 2 per unit length."""
    if W <= 0: return []
    half = W / 2
    bp = set([Fr(0), half])
    for c in P.cum:
        if 0 < c < half: bp.add(c)
        if 0 < W - c < half: bp.add(W - c)
    bp = sorted(bp); out = []
    for a, b in zip(bp, bp[1:]):
        # phi constant on the open interval (a,b); evaluate at a point strictly inside
        s = a + (b - a) / 3
        out.append((mult * P.Q(s) * P.Q(W - s), 2 * (b - a)))
    return out

def margin_of(pieces):
    agg = {}
    for v, w in pieces: agg[v] = agg.get(v, 0) + w
    cum = Fr(0); best = None
    for v in sorted(agg):
        cum += agg[v]
        if best is None or v - cum < best: best = v - cum
    return best

@lru_cache(None)
def pops(n):
    q = Fr(n, 6)
    return q, Pop(2, 6 * EPS_TOT + Fr(C_U) / q), Pop(1, 6 * EPS_TOT + Fr(C_T) / q)

def Ms(n, offsets=(0, 1, 2)):
    q, PU, PT = pops(n)
    best = None
    for i in range(201):
        kU = i * G
        Upieces = phi_pieces(PU, kU, 3)
        for d in offsets:
            kT = kU + d * G
            if kT > 1: continue
            L = Upieces + phi_pieces(PT, 1 - kT, 2)
            if not L: continue
            m = margin_of(L)
            if best is None or m < best[0]: best = (m, i, d)
    return best

# ---- W(n), W2(n) and e(n) ----
def primes_from5(limit=200):
    ps = []; x = 5
    while len(ps) < 40:
        if all(x % p for p in range(2, int(x**0.5) + 1)): ps.append(x)
        x += 2 if x % 6 == 5 else 4  # units only (5,7,11,13,...)
    return ps
P5 = primes_from5()
def W(n):
    w, pr = 0, 1
    for p in P5:
        if pr * p > n: break
        pr *= p; w += 1
    return w
@lru_cache(None)
def minmax_split(w):
    """min over 2-partitions of the first w primes>=5 of the max of the two products."""
    ps = P5[:w]; tot = 1
    for p in ps: tot *= p
    best = tot
    for mask in range(1 << (w - 1)):   # fix last prime in group B
        a = 1
        for i in range(w - 1):
            if mask >> i & 1: a *= ps[i]
        b = tot // a
        if max(a, b) < best: best = max(a, b)
    return best
def W2(n):
    # first w primes split into two products <= n is optimal (exchange argument)
    w = 0
    while minmax_split(w + 1) <= n: w += 1
    return w
def e_of(n): return min(2 ** W2(n), 4 ** W(n))

# ---- Lemma A.4 defect existence ----
def defect(n, e_over_q=None):
    q, PU, PT = pops(n)
    eq = Fr(e_of(n)) / q if e_over_q is None else e_over_q
    TU = lambda k, v: v - k - eq / 2
    UU = lambda k, v: k - 2 * (1 - v) - eq - Fr(3) / q
    # pieces of Q_U on (0,1]: Q = vals[i] on (cum[i-1], cum[i]]
    edges = [Fr(0)] + [c for c in PU.cum if 0 < c < 1] + [Fr(1)]
    worst = None; worstUU = None
    for a, b in zip(edges, edges[1:]):
        v = PU.Q(b)
        cands = [a, b]
        # crossing of TU (decreasing) and UU (increasing)
        kx = (v - eq / 2 + 2 - 2 * v + eq + Fr(3) / q) / 2
        if a < kx < b: cands.append(kx)
        m = min(max(TU(k, v), UU(k, v)) for k in cands)
        if worst is None or m < worst: worst = m
        if b > Fr(19, 20):
            u = UU(max(a, Fr(19, 20)), v)
            if worstUU is None or u < worstUU: worstUU = u
    return worst, worstUU

def ineq(n, verbose=True):
    q, PU, PT = pops(n)
    e = e_of(n)
    Ddisc = PU.jumps() + PT.jumps() + 4
    M, i, d = Ms(n)
    D = q / 20
    s = 2 * G * q + 3 + S_O
    Delta0 = M * q - Ddisc - e - D
    I = q / 2 - D - e
    sl1 = Delta0 - s - TAU * q
    sl2 = I - s - TAU * q
    dw, duu = defect(n)
    ok = sl1 >= 0 and sl2 >= 0 and dw > 0 and duu > 0
    if verbose:
        print(f"n={n} e={e} W={W(n)} W2={W2(n)} Ddisc={Ddisc} M_s={M} ({float(M):.6f}) at i={i} off={d}g; "
              f"slack1={float(sl1):.4f} demands ({float(sl1/q):.5f} q); slack2={float(sl2/q):.4f} q; "
              f"defect minmax={float(dw):.5f} ({dw}) UU[.95,1]={float(duu):.5f}; OK={ok}")
    return ok, sl1, M

def boxes():
    out = []; a = H
    while a < 2:
        b = Fr(0)
        while b < min(a + H, 1):
            c = Fr(0)
            while c < 1:
                kl, kh = a, a + H; rh = min(b + H, kh, Fr(1)); muh = c + H
                jlo0 = max(Fr(0), muh - (1 - rh)); jhi0 = min(kl, muh)
                out.append((a, b, c, rh, jhi0 < jlo0))
                c += H
            b += H
        a += H
    return out

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'ineq':
        for x in sys.argv[2:]: ineq(int(x))
    elif mode == 'margin':
        for x in sys.argv[2:]:
            M = Ms(int(x)); M01 = Ms(int(x), (0, 1))
            print(x, M[0], float(M[0]), M[1], M[2], "| grid{0,g}:", M01[0], float(M01[0]))
    elif mode == 'scan':
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        for n in range(lo, hi + 1):
            ok, sl, M = ineq(n, verbose=False)
            print(n, ok, float(sl), M)
    elif mode == 'boxes':
        B = boxes(); st = [b for b in B if b[4]]
        print("total boxes", len(B), "strip", len(st))
        print("strip:", [(str(a), str(b), str(c)) for a, b, c, _, _ in st])
        print("all b==a:", all(a == b for a, b, *_ in st), "all c=19/20:", all(c == Fr(19, 20) for _, _, c, *_ in st),
              "max kh-rl:", max(a + H - b for a, b, *_ in st))
