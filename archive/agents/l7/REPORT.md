# L7 report (transcribed by the lead)

**Result.** mainConjectureUpTo_84 : MainConjectureUpTo 84 (lean/Erdos883/UpToN84.lean).
- No sorry or native_decide. Axioms: standard (re-verified by the lead).
- The agent was stopped at the lead's request after L6 reached 500. N85C29 was aborted, so N85 is incomplete.

**New proved lemmas**
- TreeCert4: graph-domination WLOG. If every a coprime to x is coprime to y, then y may replace x. For example N53C17 drops from 49,049 nodes to 318.
- TreeCert4d: lift_nonunit (2|n+1 or 3|n+1 gives f(n+1)=f(n)+1) and lift_prime (n+1 prime).
- TreeCert4b/4c: base-128 and bitmask checkers (goT6).
- TreeCert4e: chunked predecessor check.
- TreeCert4f: stmt_split.

**Size.** 34 certificate modules, 141,713 nodes, about 70 min of kernel time. Largest: N84C29, 2,266 s, 2.98 GB.

**Generator.** scripts/cert3_*.

**Leftovers.** Unused Certs3 modules for n=56-59 and 61-63; partial N85 modules.
