# U1: check Lemma A.2 hypothesis "only one factor of phi jumps at a breakpoint":
# count pairs of discontinuities c1<=c2 of Q with c1+c2 = W (window), for every grid window.
import sys
from fractions import Fraction as Fr
from u1_strip import pops, G
for n in map(int, sys.argv[1:]):
    q, PU, PT = pops(n)
    tot = 0; worst = 0
    for P, Ws in ((PU, [i*G for i in range(1,201)]), (PT, [1-i*G for i in range(0,200)])):
        cs = set(c for c in P.cum[:-1])
        for Wd in Ws:
            cnt = sum(1 for c in cs if 0 < c <= Wd/2 and (Wd - c) in cs)
            tot += cnt; worst = max(worst, cnt)
    print(n, "total coincidences over all windows:", tot, "max per window:", worst)
