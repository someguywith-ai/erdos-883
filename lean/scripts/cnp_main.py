#!/usr/bin/env python3
"""Generate Erdos883/CnPMain.lean: MainConjectureUpTo N from L6's mainConjectureUpTo_600, L7's lifts
and the mode-P certificates Erdos883/CnPCerts/P%04d.lean (agent L10).  Usage: cnp_main.py N"""
import sys, os
N = int(sys.argv[1])
def ivl(n):
    for a in range(n - 2, n + 1):
      for pf in ("I", "G"):
        if os.path.exists("Erdos883/CnPCerts/%s%04d.lean" % (pf, a)):
            t = open("Erdos883/CnPCerts/%s%04d.lean" % (pf, a)).read()
            import re
            lo, hi = map(int, re.search(r"all n in \[(\d+), (\d+)\]", t).groups())
            if lo <= n <= hi: return "%s%04d" % (pf, a)
    return None
def kind(n):
    if ivl(n): return "ivl"
    p = "Erdos883/CnPCerts/P%04d.lean" % n
    if os.path.exists(p):
        t = open(p).read()
        if "theorem statement" in t: return "full"
        if "theorem top" in t: return "top"
    if n % 6 == 0: raise SystemExit("missing top certificate for %d" % n)
    if n % 2 == 0 or n % 3 == 0: return "nonunit"
    if all(n % d for d in range(2, int(n**0.5) + 1)): return "prime"
    raise SystemExit("missing certificate for %d" % n)
K = {n: kind(n) for n in range(601, N + 1)}
out = ["import Erdos883.CnMain", "import Erdos883.CnLift"]
out += ["import Erdos883.CnPCerts.P%04d" % n for n in range(601, N + 1) if K[n] in ("full", "top")]
out += ["import Erdos883.CnPCerts.%s" % m for m in sorted(set(ivl(n) for n in range(601, N + 1) if K[n] == "ivl"))]
out += ["""
/-!
# Erdős #883 for all `n ≤ %d` via mode P (agent L10)

`n ≤ 600`: agent L6's `Cn.mainConjectureUpTo_600`. `601 ≤ n ≤ %d`: the verified mode-P checker
(Erdos883/CnPCheck.lean, sieve pool bounds of agent L4), one interval certificate per
`[6k-1, 6k+1]` (Erdos883/CnPCerts/I*.lean, all `m`), the other `n` by L7's lift lemmas
(Erdos883/CnLift.lean).
-/

namespace Erdos883
namespace CnP

open Erdos883.Cn
""" % (N, N)]
out.append("theorem mainConjectureUpTo_P%d : MainConjectureUpTo %d := by" % (N, N))
p = "mainConjectureUpTo_600"
for n in range(601, N + 1):
    k = K[n]
    if k == "ivl":
        rhs = "upTo_succ %s (%s.statement %d (by norm_num) (by norm_num))" % (p, ivl(n), n)
    elif k == "full":
        rhs = "upTo_succ %s (P%04d.statement %d le_rfl le_rfl)" % (p, n, n)
    elif k == "top":
        rhs = "upTo_succ_top %s (by decide) P%04d.top" % (p, n)
    elif k == "nonunit":
        rhs = "upTo_succ_nonunit %s (by decide) (by decide)" % p
    else:
        rhs = "upTo_succ_prime %s (by decide) (by decide) (by decide) (by decide +kernel)" % p
    out.append("  have u%d : MainConjectureUpTo %d := %s" % (n, n, rhs))
    p = "u%d" % n
out.append("  exact %s\n" % p)
out.append("end CnP\nend Erdos883")
open("Erdos883/CnPMain.lean", "w").write("\n".join(out) + "\n")
print("ivl:", [n for n in K if K[n] == "ivl"])
print("full:", [n for n in K if K[n] == "full"])
print("top:", [n for n in K if K[n] == "top"])
