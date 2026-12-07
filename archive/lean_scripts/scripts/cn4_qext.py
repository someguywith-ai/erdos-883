#!/usr/bin/env python3
"""L12: extract the 40-bit entries of QU/QT from an L13 base data file (packL 16000 [...]).
usage: cn4_qext.py B03001D.lean out.txt   (writes: line 'QU n e0 e1 ...', line 'QT n ...')"""
import sys, re
s = open(sys.argv[1]).read()
out = []
for name in ('QU', 'QT'):
    m = re.search(r'def ' + name + r' : ℕ := packL 16000 \[(.*?)\]', s, re.S)
    pieces = [int(x.strip(), 16) for x in m.group(1).split(',')]
    v = 0
    for p in reversed(pieces): v = p + (v << 16000)
    ents = []
    while v: ents.append(v & ((1 << 40) - 1)); v >>= 40
    out.append(name + ' ' + str(len(ents)) + ' ' + ' '.join(map(str, ents)))
open(sys.argv[2], 'w').write('\n'.join(out) + '\n')
print([len(l.split()) - 2 for l in out])
