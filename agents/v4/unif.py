# V4: test the interval Uniform Lemma directly: for each (box, option, M) admissible in the interval evaluation
# (u1, e(N2), THR(N2), TwoSidedDist(N1,N2)), check admissible at single n with the per-n exact model
# (TwoSidedDist(n,n), u=6/n, e(n), THR(n)) and G_n*q_n >= G_int*q1 ... (actually G_n >= G_int in q-units).
import sys, json, random
sys.path.insert(0, '/home/user/erdos883/agents/m1')
import m1core as C
from fractions import Fraction as F
N1, N2 = int(sys.argv[1]), int(sys.argv[2]); ns = [int(x) for x in sys.argv[3].split(',')]
Ms = [400, 100, 25, 12]; H = F(1, 20)
random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 0)
crit = [tuple(F(z) for z in b) for b in json.load(open('/home/user/erdos883/agents/m1/crit_m1.json'))]
allb = []
a = H
while a < 2:
    b = F(0)
    while b < min(a + H, 1):
        c = F(0)
        while c < 1: allb.append((a, b, c)); c += H
        b += H
    a += H
boxes = crit + random.sample(allb, 25) + [(F(9,10),F(1,10),F(19,20)), (F(39,20),F(0),F(19,20)), (F(39,20),F(19,20),F(19,20)), (F(1),F(19,20),F(0))]
tab = C.rho_table(N2)
def ev(dist, u, e, THR, n_lo):
    q = 1 / u
    out = {}
    for M in Ms:
        ctx = C.Ctx(dist, u, M, THR)
        for box in boxes:
            a, b, c = box
            kh = a + H if a + H < 2 else 2 + F(6, n_lo)
            bp = C.boxpar_gen(a, kh, b, b + H, c + H)
            if bp[6] < bp[5]: continue
            for opt in C.options_explicit():
                st = C.build_explicit(ctx, bp, *opt)
                if st is None: continue
                C.compress(st); g = C.slack_pv(st, u, e, 16, 6)
                rk = C.runs_at_keys(st); rmax = max(rk) if rk else 0
                side = q / 5 - 2 - (e + 16 + 6 + rmax + q * st['D'])
                out[(box, opt, M)] = (g, side)
    return out
I = ev(C.TwoSidedDist(N1, N2, tab), F(6, N1), F(2 ** C.W2(N2)), 2 ** max(5, C.Wn(N2)) + 2, N1)
print('interval evals', len(I))
for n in ns:
    Pn = ev(C.TwoSidedDist(n, n, tab), F(6, n), F(2 ** C.W2(n)), 2 ** max(5, C.Wn(n)) + 2, n)
    lost = [k for k in I if k not in Pn]; worse = [(k, float(I[k][0]-Pn[k][0])) for k in I if k in Pn and Pn[k][0] < I[k][0]]
    sidew = [k for k in I if k in Pn and I[k][1] >= 0 and Pn[k][1] < 0]
    print(f'n={n}: lost options {len(lost)}, G decreases {len(worse)}, side-cond lost {len(sidew)}', lost[:3], worse[:3])
