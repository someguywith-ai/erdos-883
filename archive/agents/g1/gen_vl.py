# Coarse value table for the CRT model (G1).  Input: the SP literal (Box.sigPairs) printed by Lean.
# Output: Lean defs VLc (values on grid 1/G, masses rounded up to 1/D) and IXc.
import re, sys
from fractions import Fraction as F
import math
src = open(sys.argv[1]).read()
G = int(sys.argv[2]) if len(sys.argv) > 2 else 200
D = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
sp_part = src[src.index('def SP'):]
pairs = re.findall(r'\(\((-?\d+)(?: / (\d+))? : ℚ\), \((-?\d+)(?: / (\d+))? : ℚ\)\)', sp_part)
SP = [(F(int(a), int(b) if b else 1), F(int(c), int(d) if d else 1)) for a, b, c, d in pairs]
assert len(SP) == 512, len(SP)
grid = [F(G // 2 + i, G) for i in range(0, (9 * G) // 10 - G // 2 + 1)]  # 1/2 .. 9/10
ix = []
bucket = [F(0)] * len(grid)
for v, m in SP:
    j = max(i for i, g in enumerate(grid) if g <= v)
    ix.append(j)
    bucket[j] += m
# drop empty buckets (keep index 0)
keep = [0] + [j for j in range(1, len(grid)) if bucket[j] > 0]
remap = {j: k for k, j in enumerate(keep)}
ix = [remap[j] for j in ix]
def up(x):
    return F(math.ceil(x * D), D)
VL = [(grid[j], up(bucket[j])) for j in keep]
def q(x):
    return f"({x.numerator} : ℚ)" if x.denominator == 1 else f"({x.numerator} / {x.denominator} : ℚ)"
print("def VLc : List (ℚ × ℚ) := [" + ", ".join(f"({q(a)}, {q(b)})" for a, b in VL) + "]")
print()
print("def IXc : List ℕ := " + str(ix))
print(f"-- entries {len(VL)}, total mass {float(sum(b for a,b in VL))}", file=sys.stderr)
