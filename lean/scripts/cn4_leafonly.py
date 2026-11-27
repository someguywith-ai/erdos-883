#!/usr/bin/env python3
"""L12: strip a certificate to its leaf-tree checks only (no base check, no statement), for timing.
usage: cn4_leafonly.py in.lean out.lean"""
import sys, re
src = open(sys.argv[1]).read().splitlines()
out = []
for l in src:
    if l.startswith('theorem hb') or l.startswith('theorem s') or l.startswith('theorem statement') or l.startswith('theorem top'):
        break
for l in src:
    if l.startswith('import') or l.startswith('set_option') or l.startswith('namespace') or l.startswith('open') \
       or l.startswith('def ') or re.match(r'theorem b\d', l) or l.startswith('end '):
        out.append(l)
open(sys.argv[2], 'w').write('\n'.join(out) + '\n')
