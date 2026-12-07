#!/usr/bin/env python3
"""cnx_main.py S cp1 cp2 ... : write Erdos883/CnMainX.lean, the checkpoints Cn.mainConjectureUpTo_cp
(S < cp1 < cp2 < ...), chained from Cn.mainConjectureUpTo_S (CnMain) through the mode-P interval
certificates Erdos883/CnCertsX/Q<6k-1> (n % 6 in {0, 1, 5}) and L7's nonunit lift (other n)."""
import sys, os
S = int(sys.argv[1]); cps = sorted(int(a) for a in sys.argv[2:]); assert cps and cps[0] > S
E = cps[-1]
def q(n):
    k = (n + 1) // 6; assert 6 * k - 1 <= n <= 6 * k + 1
    M = "Q%04d" % (6 * k - 1); assert os.path.exists("Erdos883/CnCertsX/%s.lean" % M), M; return M
Ms = sorted({q(n) for n in range(S + 1, E + 1) if n % 6 in (0, 1, 5)})
out = ["import Erdos883.CnMain", "import Erdos883.CnLift"] + ["import Erdos883.CnCertsX.%s" % M for M in Ms]
out.append("""
/-!
# Erdős #883 for all `n ≤ %d` (agent L11)

`n ≤ %d`: `Cn.mainConjectureUpTo_%d` (Erdos883/CnMain.lean). `%d < n ≤ %d`: agent L12's mode-P
interval certificates `[6k-1, 6k+1]` (Erdos883/CnCertsX/, checked by `CnP4.statement_of_boxOK4N`,
Erdos883/CnCheck4.lean, on agent L13's base `B03001` and, above 3001, on 300-wide bases
`CnCertsX/BX<H>` made with L13's generator) for `n ≡ 0, ±1 (mod 6)`, and L7's lift
`upTo_succ_nonunit` (Erdos883/CnLift.lean) for the other `n`.
-/

namespace Erdos883
namespace Cn
""" % (E, S, S, S, E))
prev, lo = "mainConjectureUpTo_%d" % S, S + 1
for cp in cps:
    out.append("theorem mainConjectureUpTo_%d : MainConjectureUpTo %d := by" % (cp, cp))
    p = prev
    for n in range(lo, cp + 1):
        if n % 6 in (0, 1, 5):
            rhs = "upTo_succ %s (CnX.%s.statement %d (by norm_num) (by norm_num))" % (p, q(n), n)
        else:
            rhs = "upTo_succ_nonunit %s (by decide) (by decide)" % p
        out.append("  have u%d : MainConjectureUpTo %d := %s" % (n, n, rhs)); p = "u%d" % n
    out.append("  exact %s\n" % p)
    prev, lo = "mainConjectureUpTo_%d" % cp, cp + 1
out.append("end Cn\nend Erdos883")
open("Erdos883/CnMainX.lean", "w").write("\n".join(out) + "\n")
