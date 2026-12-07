#!/usr/bin/env python3
"""L2: write Erdos883/UpToN<N>.lean proving MainConjectureUpTo N from the Certs2 modules.
usage: cert_upto.py N > Erdos883/UpToN<N>.lean"""
import sys

N = int(sys.argv[1])
imp = ["import Erdos883.UpTo23"]
body = []
for n in range(24, N + 1):
    q = n // 6
    for m in range(2, q + 1):
        imp.append(f"import Erdos883.Certs2.N{n}C{2*m+1}")
    cases = "\n".join(f"  · exact cycle_N{n}C{2*m+1} A hA hc" for m in range(2, q + 1))
    body.append(f"""theorem upToN_case{n} (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 {n}) (hc : f {n} < A.card)
    (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ {q}) : HasCycle A (2 * m + 1) := by
  interval_cases m
{cases}
""")
calls = "\n".join(f"  · exact upToN_case{n} A hA hc m (by omega) (by omega)" for n in range(24, N + 1))
print("\n".join(imp))
print(f"""
/-!
# The main conjecture for all `n ≤ {N}` (agent L2)

`n ≤ 23`: `mainConjectureUpTo_twentythree`; `m = 1`: Theorem P. For `24 ≤ n ≤ {N}` and
`2 ≤ m ≤ n/6`: the search-tree certificates `cycle_N<n>C<2m+1>` (`Erdos883/Certs2`, checker and
domination WLOG in `Erdos883/TreeCert2.lean`), each checked by `decide +kernel`.
-/

namespace Erdos883
""")
print("\n".join(body))
print(f"""theorem mainConjectureUpTo_{N} : MainConjectureUpTo {N} := by
  intro n hn A hA hc m hm hmn
  by_cases h23 : n ≤ 23
  · exact mainConjectureUpTo_twentythree n h23 A hA hc m hm hmn
  by_cases h1 : m = 1
  · subst h1; exact mainConjectureAt_one n A hA hc hmn
  have h24 : 24 ≤ n := by omega
  interval_cases n
{calls}

end Erdos883""")
