#!/usr/bin/env python3
"""U1 targeted stress: UU and fallback (m,1) shapes; kill-adversary; all real cycles verified."""
import sys, random, math
from u1_realA import World, strategy, build_A, complete, verify
lo, hi, step, seed = map(int, sys.argv[1:5]); rng = random.Random(seed)
tot = {}
for n in range(lo, hi + 1, step):
    Wd = World(n); q = Wd.q; fq = math.floor(q); st = {}
    m5 = len([x for x in Wd.units if x % 5 == 0])
    cfgs = []
    for _ in range(3):
        k = rng.randint(math.ceil(0.75 * float(q)), min(fq, len(Wd.T)))      # TU killed -> UU
        cfgs.append((k, 0, 'lowcert', 'kill'))
        k = rng.randint(max(3, math.ceil(0.05 * float(q))), min(m5, fq))       # no UU partner -> TU / fallback
        cfgs.append((k, 0, 'mult5', 'kill'))
    for k, D, uc, tc in cfgs:
        U, TA, delE, Aset = build_A(Wd, k, D, uc, tc, 'smooth', rng)
        for m in set([fq, k - 1, k - 2, max(2, k // 2), 2]):
            if not (2 <= m <= fq): continue
            out, why = strategy(Wd, U, TA, delE, m, 'light')
            if out is None: key = 'nodefect'
            else:
                cyc = out[0]; shape = out[1]
                fb = shape == 'TU' and m + 1 <= len(U)
                key = shape + ('-fallback' if fb else '')
                full, lg = complete(Wd, Aset, cyc)
                if full is None or not verify(Aset, full, m):
                    key += '-FAIL'; print("FAIL", n, k, m, uc, tc, out[1:], lg, flush=True)
            st[key] = st.get(key, 0) + 1
    for kk, v in st.items(): tot[kk] = tot.get(kk, 0) + v
    print(n, st, flush=True)
print("TOTAL", tot)
