"""V5: Step-0 stress test (oversized windows) for M1's strip windows: real top sub-windows of many sizes N."""
import sys, math, random
from fractions import Fraction as F
from bisect import bisect_right
sys.path.insert(0, '/home/user/erdos883/agents/m1')
import m1core as C
sys.path.insert(0, '/tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad/v5')
sys.argv_save = sys.argv
from cellsim import my_runs, model_bound
N1, N2, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
dist = C.TwoSidedDist(N1, N2); u = F(6, N1); q1 = F(N1, 6)
THR = 2 ** max(5, C.Wn(N2)) + 2; H = F(1, 20); G = F(1, 200)
def ctx_for(length):
    M = min(400, int(length * q1) - 2)
    return C.Ctx(dist, u, M, THR) if M >= 2 else None
worst = None; nchk = 0; viol = 0
subs = []
for a in [F(3, 20), F(1, 20), F(1, 2), F(4, 5), F(19, 20)]:
    for kl in [a, a + 3 * G, a + 9 * G]:
        kh = kl + G
        for rl in [a, kl - G if kl > a else a]:
            if rl < a or rl >= kh: continue
            rh = min(rl + G, kh, a + H, F(1)); subs.append((kl, kh, rl, rh))
for (kl, kh, rl, rh) in subs:
    d = min(kh - rl, H); SH = 4 * u
    c0 = ctx_for(F(1)); rs, x, y = c0.xy(kl, rh)
    bwin = (kl - SH - kh, kl - SH); twin = (rl - rh - SH, 1 - rh - SH)
    cb = ctx_for(bwin[1] - bwin[0]); ct = ctx_for(twin[1] - twin[0])
    for kind, p in (('TU', x), ('UU', y), ('UU0', y)):
        if p is None: continue
        for o in (0, 1):
            uut0 = kind == 'UU0'
            st = C.build_windows(cb, ct, rs, p, 'UU' if uut0 else kind, o, bwin, None if uut0 else twin, d, F(0), uut0=uut0)
            keys = sorted(set(lb for lb, _, _ in st['items']))
            for n in (N1, N2):
                q = F(n, 6)
                Nbmax = math.floor((bwin[1] - bwin[0]) * q) + 1; Ntmax = math.floor((twin[1] - twin[0]) * q) + 1
                for _ in range(6):
                    Nb = rng.choice([Nbmax, rng.randint(0, Nbmax), rng.randint(0, 5), rng.randint(Nbmax // 2, Nbmax)])
                    Nt = rng.choice([Ntmax, rng.randint(1, Ntmax), rng.randint(1, 6)])
                    def win(fam, lo, hi, N):
                        l = hi - lo
                        return sorted(dist.Q(fam, lo + l - F(N - r) / q) for r in range(1, N + 1))
                    z = win('U', *bwin, Nb)
                    if uut0: bpath = [p] + C.iseq(z) + [rs]; bend = None
                    elif len(z) >= 2: bpath = [rs] + C.iseq(z[:-1]) + [z[-1]]; bend = z[-1]
                    elif len(z) == 1: bpath = [rs, z[0]]; bend = z[0]
                    else: bpath = [rs]; bend = rs
                    lbs = [C.pos0(3 * bpath[i] * bpath[i + 1] - d) for i in range(len(bpath) - 1)]
                    if not uut0:
                        w = win('T', *twin, Nt); s0 = C.iseq(w); s1 = s0[::-1] if o else s0
                        seq = [p] + s1 + [bend]
                        lbs += [2 * seq[i] * seq[i + 1] - d for i in range(len(seq) - 1)]
                    lbs.sort()
                    for v in sorted(set(lbs) | set(keys)):
                        cnt = bisect_right(lbs, v)
                        qm, cu, R = model_bound(st, v, q)
                        ex = cnt - (qm + q * st['D'] + cu + R); nchk += 1
                        if ex >= 1: viol += 1
                        if worst is None or ex > worst[0]: worst = (float(ex), kl, rl, kind, o, n, Nb, Nt)
print(f'[V5 stripsim] N1={N1} N2={N2} subboxes={len(subs)} checks={nchk} viol(E=1)={viol} worst={worst}')
