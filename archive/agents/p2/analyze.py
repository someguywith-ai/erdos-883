#!/usr/bin/env python3
# Summarise coverage of the P2 criterion from agents/p2/out/*.txt
# E_*.txt : mode E (exact-min bounds) per-n lines "n N=.. ... PASS|FAIL"   (old format: "n N=..")
# P_*.txt : mode P, first production binary (crit_prod), per-n lines "n N=.."
# Q_*.txt : mode P, final binary (crit_prod2, TMW=64), per-n lines "n n N=.."
# P_sample: sampled n >= 82558
import glob, re, sys
res = {}   # n -> set of (mode, verdict)
for f in sorted(glob.glob('out/*.txt')):
    base = f.split('/')[-1]
    if base.startswith('val'): continue
    mode = 'E' if base.startswith('E_') else 'P'
    for line in open(f):
        if ' N=' not in line: continue
        t = line.split()
        if t[1].startswith('N='): n1 = n2 = int(t[0])
        else: n1, n2 = int(t[0]), int(t[1])
        v = 'PASS' if ' PASS ' in line else ('FAIL' if ' FAIL ' in line else None)
        if v is None: continue
        for n in range(n1, n2 + 1):
            res.setdefault(n, set()).add((mode, v))
passed = {n for n, s in res.items() if any(v == 'PASS' for _, v in s)}
failsP = sorted(n for n, s in res.items() if ('P', 'FAIL') in s)
failsE = sorted(n for n, s in res.items() if ('E', 'FAIL') in s)
print("n evaluated:", len(res), " min", min(res), " max", max(res))
print("P-mode failures:", failsP)
print("E-mode failures:", failsE)
print("n with no passing run among evaluated:", sorted(n for n in res if n not in passed))
# contiguous coverage from 54
lo = 54
n = lo
while n in passed: n += 1
print("criterion passes for EVERY n in [%d, %d]" % (lo, n - 1))
# other maximal runs above
runs = []; cur = None
for m in sorted(passed):
    if cur and m == cur[1] + 1: cur[1] = m
    else:
        if cur: runs.append(tuple(cur))
        cur = [m, m]
if cur: runs.append(tuple(cur))
big = [r for r in runs if r[1] - r[0] >= 50]
print("maximal passing runs of length>=51:", big)
print("isolated/short passing runs above %d:" % (n - 1), len([r for r in runs if r[0] > n and r[1] - r[0] < 50]))
