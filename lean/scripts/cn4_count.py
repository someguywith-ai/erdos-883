#!/usr/bin/env python3
"""L12: count leaves in cover trees of a certificate (L10 format: 0 | 1 sh j | 2/3 mid;
L12 format: 0 | 1 kind sh p G | 2/3/4 mid). usage: cn4_count.py file.lean [L10|L12]"""
import sys, re
fmt = sys.argv[2] if len(sys.argv) > 2 else 'L12'
tot = 0; famc = 0
for l in open(sys.argv[1]):
    m = re.match(r'def t[\d_]+ : List ℕ := \[(.*)\]', l)
    if not m: continue
    a = [int(x) for x in m.group(1).split(',')]
    i = 0
    while i < len(a):
        c = a[i]
        if c == 0: i += 1
        elif c == 1:
            tot += 1
            if fmt == 'L12':
                if a[i+1] == 2: famc += 1
                i += 5
            else: i += 3
        else: i += 2
print(tot, famc)
