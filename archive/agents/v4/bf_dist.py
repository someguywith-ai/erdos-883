# V4: exhaustive check of M1's TwoSidedDist (Lemma valid) on an interval: for every n in [N1,N2], every rank R,
# Q(6R/n) <= v_n[R]  (complete, since Q nondecreasing and the min rank for position s is ceil(s q));
# also Fm check at every distinct value y and y+ ; also independent re-implementation of Q from the tex.
import sys, math, bisect
sys.path.insert(0, '/home/user/erdos883/agents/m1')
import m1core as C
from fractions import Fraction as F
N1, N2 = int(sys.argv[1]), int(sys.argv[2])
step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
D = C.TwoSidedDist(N1, N2)
# independent rho
def rho(x):
    r = F(1); y = x; p = 2
    while p * p <= y:
        if y % p == 0:
            if p >= 5: r *= F(p - 1, p)
            while y % p == 0: y //= p
        p += 1
    if y > 1 and y >= 5: r *= F(y - 1, y)
    return r
sel = {'U': lambda x: x % 2 and x % 3, 'T': lambda x: x % 6 == 3}
CT = {'U': (2, F(2, 3)), 'T': (1, F(1, 2))}
bad = 0; checks = 0; mism = 0
for fam in 'UT':
    xs = [x for x in range(1, N2 + 1) if sel[fam](x)]
    rv = {x: rho(x) for x in xs}
    v1 = sorted(rv[x] for x in xs if x <= N1); v2 = sorted(rv.values())
    assert v1 == D.v1[fam] and v2 == D.v2[fam]
    c, th = CT[fam]
    def myQ(s):
        b = v2[0] if s <= 0 else v2[min(max(math.ceil(s * F(N1, 6)), 1), len(v2)) - 1]
        qb = F(N2, 6) if s <= c else F(N1, 6)
        imax = math.floor((c - s) * qb + 1 + th)
        if imax <= 0: return None
        idx = len(v1) + 1 - imax
        t = v1[idx - 1] if idx >= 1 else v2[0]
        return max(b, t)
    cur = sorted(rv[x] for x in xs if x <= N1 - 1)
    for n in range(N1, N2 + 1):
        if sel[fam](n): bisect.insort(cur, rv[n])
        if (n - N1) % step and n != N2: continue
        assert len(cur) == C.count_class(fam, n)
        for R in range(1, len(cur) + 1):
            s = F(6 * R, n)
            Qm = D.Q(fam, s); Qi = myQ(s)
            checks += 1
            if Qi is None or Qi != Qm: mism += 1
            if cur[R - 1] < Qm: bad += 1; print('VIOL Q', fam, n, R, float(cur[R-1]), float(Qm))
        # F check
        dv = sorted(set(v2))
        q = F(n, 6)
        for y in dv:
            for yy in (y, y + F(1, 10**9)):
                cnt = bisect.bisect_left(cur, yy)
                checks += 1
                if F(cnt) / q > D.Fm(fam, yy): bad += 1; print('VIOL F', fam, n, float(yy))
    # monotonicity of M1's Q on a fine grid incl. negatives and beyond c
    prev = None
    for i in range(-200, 2400 * c + 400):
        s = F(i, 2400)
        v = D.Q(fam, s)
        if prev is not None and v < prev: bad += 1; print('NONMONO', fam, s)
        prev = v
print(f'[{N1},{N2}] step {step}: checks {checks} violations {bad} myQ-mismatch {mism}')
