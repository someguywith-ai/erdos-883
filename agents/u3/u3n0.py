#!/usr/bin/env python3
"""U3: re-evaluate P1's exact certificate (p1core) with U3's derived constants C0=1 (explicit), C0=2 (bulk)
instead of C0=6, on the critical boxes at given n. Every option is evaluated (no hints)."""
import sys
from fractions import Fraction as F
sys.path.insert(0, '/home/user/erdos883/agents/p1')
import p1core as C
boxes = [tuple(F(z) for z in b.split(',')) for b in sys.argv[2].split(';')]
for n in [int(z) for z in sys.argv[1].split(',')]:
    u = F(6, n); q = F(n, 6); M = 400; e = F(2 ** C.W2(n)); RES = 16
    ctx = C.Ctx(u, M, THRcoef=2 ** max(5, C.Wn(n)) + 2)
    for box in boxes:
        out = {}
        for fam, opts, b, c0 in (('E', C.options_explicit(), C.build_explicit, (1, 6)), ('B', list(range(13)), C.build_bulk, (2, 6))):
            best = {}
            for o in opts:
                st = b(ctx, box, *o) if fam == 'E' else b(ctx, box, o)
                if st is None: continue
                C.compress(st)
                for cc in c0:
                    C.C0 = cc; g = C.slack_pv(st, u, e, RES) * q
                    if cc not in best or g > best[cc][0]: best[cc] = (g, o, st['runs'])
            out[fam] = best
        print(n, [str(z) for z in box], ' '.join(f"{fam}:C0={cc}:gap={float(v[0]):.4f}:opt={v[1]}:runs={v[2]}"
              for fam in out for cc, v in sorted(out[fam].items())), flush=True)
