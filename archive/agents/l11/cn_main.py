#!/usr/bin/env python3
"""Generate Erdos883/CnMain.lean: MainConjectureUpTo for checkpoints (default: given N plus 500).
Usage: cn_main.py N [checkpoint ...]"""
import sys
N = int(sys.argv[1])
cps = sorted(set([int(a) for a in sys.argv[2:]] + [N]))
import os
DIRS = ["CnCerts", "CnCerts2"]
def where(n):
    for d in DIRS:
        if os.path.exists("Erdos883/%s/N%04d.lean" % (d, n)): return d
    return None
def kind(n):
    d = where(n)
    if d:
        p = "Erdos883/%s/N%04d.lean" % (d, n)
        t = open(p).read()
        if "theorem statement" in t: return "full"
        if "theorem top" in t: return "top"
    if n % 6 == 0: raise SystemExit("missing top certificate for %d" % n)
    if n % 2 == 0 or n % 3 == 0: return "nonunit"
    if all(n % d for d in range(2, int(n**0.5) + 1)): return "prime"
    raise SystemExit("missing certificate for %d" % n)
K = {n: kind(n) for n in range(54, N + 1)}
out = ["import Erdos883.UpToN53", "import Erdos883.CnLift"]
out += ["import Erdos883.%s.N%04d" % (where(n), n) for n in range(54, N + 1) if K[n] in ("full", "top")]
out += ["""
/-!
# Erdős #883 for all `n ≤ %d` (agents L6, L8, L11)

`n ≤ 53`: `mainConjectureUpTo_53` (exhaustive certificates, agent L2).
`54 ≤ n ≤ %d`: the verified finite criterion `cnCheck` (Erdos883/CnCheck.lean), one certificate
module per `n` (Erdos883/CnCerts/; from 626 on Erdos883/CnCerts2/, checked through agent L8's
faster but provably equal evaluator Erdos883/CnCheck2.lean), each checked by `decide +kernel`;
from 1701 on, the largest `m` of a certificate are checked box by box (agent L11,
Erdos883/CnSplit.lean) so that no single kernel check exceeds the memory budget;
above 500 only for composite
`n` coprime to 6 (all `m`) and for `6 ∣ n` (new top `m`), the other `n` by L7's lift lemmas
(Erdos883/CnLift.lean).
-/

namespace Erdos883
namespace Cn

theorem upTo_succ {N : ℕ} (h : MainConjectureUpTo N)
    (hs : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (N + 1) → f (N + 1) < A.card →
      ∀ m, 1 ≤ m → m ≤ (N + 1) / 6 → HasCycle A (2 * m + 1)) :
    MainConjectureUpTo (N + 1) := by
  intro n hn
  rcases Nat.lt_or_ge n (N + 1) with h' | h'
  · exact h n (by omega)
  · have : n = N + 1 := by omega
    subst this; exact hs
""" % (N, N)]
prev, lo = "mainConjectureUpTo_53", 54
for cp in cps:
    out.append("theorem mainConjectureUpTo_%d : MainConjectureUpTo %d := by" % (cp, cp))
    p = prev
    for n in range(lo, cp + 1):
        k = K[n]
        if k == "full":
            rhs = "upTo_succ %s N%04d.statement" % (p, n)
        elif k == "top":
            rhs = "upTo_succ_top %s (by decide) N%04d.top" % (p, n)
        elif k == "nonunit":
            rhs = "upTo_succ_nonunit %s (by decide) (by decide)" % p
        else:
            rhs = "upTo_succ_prime %s (by decide) (by decide) (by decide) (by decide +kernel)" % p
        out.append("  have u%d : MainConjectureUpTo %d := %s" % (n, n, rhs))
        p = "u%d" % n
    out.append("  exact %s\n" % p)
    prev, lo = "mainConjectureUpTo_%d" % cp, cp + 1
out.append("end Cn\nend Erdos883")
open("Erdos883/CnMain.lean", "w").write("\n".join(out) + "\n")
