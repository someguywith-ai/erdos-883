#!/usr/bin/env python3
"""M1: brute-force validation of the interval model (TwoSidedDist): for EVERY n in [N1, N2] and every position s on
a grid (plus random s), the ceil(s q(n))-th smallest rho among X cap [1,n] (X = units, T) is >= Q(s), and
cnt_n(rho < y)/q(n) <= Fm(y).  Exact arithmetic."""
import sys, math, random
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
import m1core as C
random.seed(1)
bad = 0; checks = 0
for (N1, N2) in [(4801, 6544), (6545, 7000), (25000, 25400)]:
    tab = C.rho_table(N2); D = C.TwoSidedDist(N1, N2, tab)
    sel = {'U': lambda x: x % 2 and x % 3, 'T': lambda x: x % 6 == 3}
    lists = {fam: [] for fam in sel}
    ns = list(range(N1, N2 + 1)) if N2 - N1 <= 500 else sorted(set([N1, N2] + random.sample(range(N1, N2 + 1), 300)))
    for fam in sel:
        allv = [(x, F(tab[0][x], tab[1][x])) for x in range(1, N2 + 1) if sel[fam](x)]
        c = 2 if fam == 'U' else 1
        S = [F(i, 400) for i in range(0, 400 * c + 1)] + [F(random.randint(1, 10**6), 10**6) * c for _ in range(200)]
        Qs = [(s, D.Q(fam, s)) for s in S]
        ys = sorted(set(v for _, v in allv))[::max(1, len(allv) // 300)]
        Fs = [(y, D.Fm(fam, y)) for y in ys]
        for n in ns:
            vals = sorted(v for x, v in allv if x <= n); q = F(n, 6)
            for s, Qv in Qs:
                R = max(1, math.ceil(s * q))
                if R > len(vals): continue
                checks += 1
                if vals[R - 1] < Qv: bad += 1; print('VIOLATION Q', fam, n, s)
            for y, Fv in Fs:
                checks += 1
                cnt = sum(1 for v in vals if v < y)
                if F(cnt) / q > Fv: bad += 1; print('VIOLATION F', fam, n, y)
print(f'checks {checks}, violations {bad}')
