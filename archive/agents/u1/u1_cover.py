#!/usr/bin/env python3
"""U1 Task 3: every integer (k,r) with 1<=k<=#units, 0<=r<=min(k-1,|T|) and kappa>=1/20 lies in a closed box
[a,a+h]x[b,min(b+h,a+h,1)] of the S2/P1 grid (mu is independent: [c,c+h], c=0..19/20 covers (0,1]).
Reports uncovered points and how many points are covered ONLY by strip boxes / ONLY by non-strip boxes."""
import sys
from fractions import Fraction as Fr
H = Fr(1, 20)
def boxes_kr():
    out = []; a = H
    while a < 2:
        b = Fr(0)
        while b < min(a + H, 1):
            rh = min(b + H, a + H, Fr(1)); out.append((a, a + H, b, rh)); b += H
        a += H
    return out
BX = boxes_kr()
for n in map(int, sys.argv[1:]):
    q = Fr(n, 6); nunits = sum(1 for x in range(1, n + 1) if x % 2 and x % 3); nT = (n + 3) // 6
    unc = []; npts = 0
    for k in range(1, nunits + 1):
        kap = k / q
        if kap < H: continue          # S1 regime
        cand = [bx for bx in BX if bx[0] <= kap <= bx[1]]
        for r in range(0, min(k - 1, nT) + 1):
            rt = r / q; npts += 1
            if not any(b <= rt <= rh for _, _, b, rh in cand):
                unc.append((k, r, float(kap), float(rt)))
    print(n, "q", float(q), "units", nunits, "|T|", nT, "points", npts, "uncovered", len(unc), unc[:6])
