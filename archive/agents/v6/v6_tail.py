#!/usr/bin/env python3
"""V6: tail of S1's inequality (M_T - 1/200 - 1/20) q >= 518 + X + e(n) for all n >= 81,578, exact Fractions.
M_T(q) is nondecreasing in q (S1 4.6: q enters only via the atom 799/q), so for n >= 81,578 LHS/q >= M0 - 11/200
with M0 = M_T(81578) = 27877/63800 (reproduced by v6_f1_smallk.py). RHS/q = 6(518+X+e(n))/n. With e(n) <= 4^{W(n)}
(W2 <= 2W), RHS/q is decreasing in n on each plateau of W, so its sup over n >= 81,578 is attained at n = 81,578
or at a plateau start P_w (w >= 5); (518+X)/P_w and 4^w/P_w both decrease in w (4 < p_{w+1}), so only w = 5 matters,
but we list w = 5..12 anyway.  Same with the sharper e = 2^{W2} at its breakpoints."""
from fractions import Fraction as F
M0 = F(27877, 63800); L = M0 - F(1, 200) - F(1, 20)
ps = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
Pw = []; P = 1
for p in ps: P *= p; Pw.append(P)
W2br = [(6545, 7), (33649, 8), (187891, 9), (1113959, 10), (7159295, 11), (46750697, 12), (320489005, 13)]
print("LHS/q lower bound M0 - 11/200 =", L, "=", float(L))
for X in (0, 514, 1026):
    pts = [(81578, 4 ** 4)] + [(Pw[w - 1], 4 ** w) for w in range(5, 13)]
    sup4 = max(F(6 * (518 + X + e), n) for n, e in pts)
    pts2 = [(81578, 2 ** 8)] + [(n, 2 ** w) for n, w in W2br if n > 81578]
    sup2 = max(F(6 * (518 + X + e), n) for n, e in pts2)
    print(f"X={X}: sup RHS/q (e=4^W) = {float(sup4):.5f}; (e=2^W2, breakpoints to 3.2e8) = {float(sup2):.5f};"
          f" worst-case slack >= {float((L - sup4) * F(81578, 6)):.1f} demands at q=q0 scale; holds: {L > sup4}")
    for n, e in pts[:3]:
        print(f"    n={n}: RHS/q={float(F(6*(518+X+e), n)):.5f}, slack lower bound {float(L*F(n,6) - 518 - X - e):.1f}")
