#!/usr/bin/env python3
"""V6: effect of U1's F1 (two jumps of the quantile at one breakpoint) on S1's small-kappa certificate.

Independent re-implementation (exact Fractions) of S1's T-only model (agents/s1/smallk_cert.py):
  T population: CRT residue values cert = max(1/2, (9/10) rho_31) with atom a_T = 6*EPS + 799/q at 1/2.
  Q = LEFT-continuous left inverse of F_T (Q(s) = min{y : F_T(y) >= s}), a step function with J jumps.
  Window (top', l'), lam = top' - l', phi(s) = Q(lam+s) Q(top'-s), s in (0, l'/2]; LB level 2 phi (q-units),
  Mass'(w) = 2 * |{s : 2phi(s) <= w}|.  M(top',l') = inf_w (w - Mass'(w)), M_T = min over S1's grid.

For every grid window it also computes, exactly:
  * C  = number of coincidences (jumps c1 < c2 of Q with c1 + c2 = lam + top', both strictly inside the window,
         i.e. a breakpoint where BOTH factors of phi jump -- the F1 situation), plus midpoint jumps;
  * X  = max_w [ 2 #{i>=1 : i/q <= l'/2, 2phi(i/q) <= w} - q Mass'(w) ]  (true discretisation excess in demands,
         lattice values evaluated with the left-continuous Q, so isolated points at double breakpoints are counted);
  * P  = number of pieces (open intervals + singletons whose value differs from both neighbours) of (0, l'/2].
Lemma (L-disc) as stated claims X <= J + 2 (J = number of jumps of Q).  V6's corrected proof: P <= J + 1 always
(also with coincidences), hence X <= 2 ceil(P/2) <= J + 2.

usage: python3 -I v6_f1_smallk.py n [n ...]"""
import sys, itertools, math
from fractions import Fraction as Fr
from bisect import bisect_left

ETA = Fr(1, 10); EPS = Fr(61, 10**7); CT = Fr(799); G = Fr(1, 200); KMAX = Fr(1, 20)
PR = [5, 7, 11, 13, 17, 19, 23, 29, 31]

sig = {}
for bits in itertools.product((0, 1), repeat=len(PR)):
    dn = Fr(1); rn = Fr(1)
    for p, b in zip(PR, bits):
        if b: dn *= Fr(1, p); rn *= Fr(p - 1, p)
        else: dn *= Fr(p - 1, p)
    v = max(Fr(1, 2), (1 - ETA) * rn); sig[v] = sig.get(v, 0) + dn
VALS = sorted(sig)


def model(n):
    q = Fr(n, 6); atom = 6 * EPS + CT / q
    TV = [Fr(1, 2)] + VALS; TC = [atom]; acc = atom
    for v in VALS: acc += sig[v]; TC.append(acc)
    # jump points of Q = thresholds TC[i] (i < last) where the value actually changes
    jumps = [TC[i] for i in range(len(TC) - 1) if TV[i + 1] != TV[i]]
    return q, TV, TC, jumps


def W2(n):
    ps = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    # exact: maximise |P1|+|P2|, disjoint, products <= n. Search over subsets of first 14 primes by DFS.
    best = [0]
    def dfs(i, p1, p2, c):
        if c + (len(ps) - i) <= best[0]: return
        if i == len(ps):
            best[0] = max(best[0], c); return
        p = ps[i]
        if p1 * p <= n: dfs(i + 1, p1 * p, p2, c + 1)
        if p2 * p <= n: dfs(i + 1, p1, p2 * p, c + 1)
        dfs(i + 1, p1, p2, c)
    dfs(0, 1, 1, 0)
    return best[0]


def Wn(n):
    w = 0; P = 1
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
        if P * p <= n: P *= p; w += 1
        else: break
    return w


def run(n):
    q, TV, TC, jumps = model(n)
    J = len(jumps)
    def Q(s):  # left-continuous left inverse
        return TV[min(bisect_left(TC, s), len(TV) - 1)]
    tops = []; t = Fr(1)
    while t >= 1 - KMAX - 2 * G: tops.append(t); t -= G
    MT = None; Xmax = None; Ctot = 0; Cmax = 0; Pmax = 0; nwin = 0
    for top in tops:
        l = G
        while l <= top:
            nwin += 1
            lam = top - l; L = l / 2; mid = lam + L
            bset = set()
            for c in jumps:
                if lam < c <= mid: bset.add(c - lam)
                if mid <= c < top: bset.add(top - c)
            # coincidences: c1 < mid < c2, c1 + c2 = lam + top ; or c == mid (both factors jump at L)
            js = set(jumps)
            C = sum(1 for c in jumps if lam < c < mid and (lam + top - c) in js) + (1 if mid in js else 0)
            Ctot += C; Cmax = max(Cmax, C)
            bps = sorted(b for b in bset if 0 < b <= L)
            pts = [Fr(0)] + bps + ([L] if not bps or bps[-1] != L else [])
            phi = lambda s: 2 * Q(lam + s) * Q(top - s)
            pieces = []  # (value, measure, lattice count), in order of s
            for a, b in zip(pts, pts[1:]):
                m = (a + b) / 2
                cnt = math.ceil(b * q) - math.floor(a * q) - 1
                pieces.append([phi(m), b - a, max(cnt, 0)])
                if b in bset or b == L:   # singleton {b}
                    lat = 1 if (b * q).denominator == 1 else 0
                    pieces.append([phi(b), Fr(0), lat])
            # merge singletons into an equal-valued neighbour to count genuine pieces
            merged = []
            for pc in pieces:
                if merged and merged[-1][0] == pc[0]:
                    merged[-1][1] += pc[1]; merged[-1][2] += pc[2]
                else: merged.append(list(pc))
            Pmax = max(Pmax, len(merged))
            # margin and excess
            lv = sorted(merged, key=lambda x: x[0])
            cumM = Fr(0); cumC = 0; i = 0; best = None; X = None
            while i < len(lv):
                v = lv[i][0]
                while i < len(lv) and lv[i][0] == v:
                    cumM += 2 * lv[i][1]; cumC += lv[i][2]; i += 1
                mm = v - cumM
                if best is None or mm < best: best = mm
                ex = 2 * cumC - q * cumM
                if X is None or ex > X: X = ex
            if MT is None or best < MT[0]: MT = (best, top, l)
            if Xmax is None or X > Xmax[0]: Xmax = (X, top, l)
            l += G
    e = 2 ** W2(n); e4 = 4 ** Wn(n)
    base = (MT[0] - G - KMAX) * q
    print(f"n={n} q={q} ({float(q):.4f})  J(jumps of Q)={J}  windows={nwin}")
    print(f"  M_T = {MT[0]} = {float(MT[0]):.8f} at top'={MT[1]}, l'={MT[2]}")
    print(f"  coincidences (F1 breakpoints): total over windows {Ctot}, max per window {Cmax}")
    print(f"  max #pieces per window P = {Pmax}  (corrected bound J+1 = {J+1})")
    print(f"  max true discretisation excess X = {float(Xmax[0]):.4f} demands at top'={Xmax[1]}, l'={Xmax[2]}"
          f"  (lemma bound J+2 = {J+2}; S1 uses 515)")
    print(f"  e(n)=2^W2={e}, 4^W={e4}")
    for lab, extra in (("as stated / V6-corrected lemma (+0)", 0), ("U1-style (+J_max+1 = 514)", 514),
                       ("W1 conservative (+2J_max = 1026)", 1026)):
        s = base - 518 - extra - e
        s4 = base - 518 - extra - e4
        print(f"  slack {lab}: {float(s):.4f} demands (e=2^W2: exact {s}); with e=4^W: {float(s4):.4f}")
    return MT[0]


if __name__ == '__main__':
    for a in sys.argv[1:]:
        run(int(a)); sys.stdout.flush()
