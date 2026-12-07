#!/usr/bin/env python3
"""L7: write Erdos883/UpToN<N>.lean proving MainConjectureUpTo N (N >= 54) from L2's
mainConjectureUpTo_53, the lift lemmas of Erdos883/TreeCert4d.lean and the Certs3 certificates.
For each n = 54..N (k = 2m+1):
  * gcd(n,6) > 1, 6 ∤ n : StmtAt n k from StmtAt (n-1) k (lift_nonunit), every m;
  * 6 | n               : the same for m < n/6, certificate N<n>C<k> for m = n/6;
  * n prime             : lift_prime, every m;
  * n composite, gcd(n,6)=1 : certificates for every m.
usage: cert3_upto.py N > Erdos883/UpToN<N>.lean ; prints the needed modules to stderr"""
import sys
from math import gcd

N = int(sys.argv[1])
KEEP = {}
try:
    for l in open("/home/user/erdos883/agents/l7/keep"):
        a, b = map(int, l.split())
        KEEP[a] = b
except Exception:
    pass
isprime = lambda p: p > 1 and all(p % d for d in range(2, int(p ** 0.5) + 1))
need = []
body = []
for n in range(54, N + 1):
    q = n // 6
    prev = f"stmt_{n-1}" if n > 54 else "stmt_53"
    if gcd(n, 6) > 1 and n % 6:
        pf = f"lift_nonunit (n := {n-1}) (by norm_num) ({prev} m hm (by omega))"
    elif n % 6 == 0:
        need.append((n, q))
        pf = (f"by\n  rcases (show m ≤ {q - 1} ∨ m = {q} by omega) with h | rfl\n"
              f"  · exact lift_nonunit (n := {n-1}) (by norm_num) ({prev} m hm (by omega))\n"
              f"  · exact fun A hA hc => cycle_N{n}C{2*q+1} A hA hc")
    elif isprime(n):
        pf = (f"lift_prime (n := {n-1}) (by norm_num) (by omega) (by norm_num) (by norm_num) (by decide +kernel)\n"
              f"    ({prev} m hm (by omega))")
    elif n in KEEP:
        need += [(n, m) for m in range(2, q + 1)]
        cases = "\n".join(f"  · exact stmt_split (n := {n-1}) (by norm_num) (by norm_num) (by norm_num) PredN{n}.hPT\n"
                          f"      (by decide +kernel) (by norm_num) ({prev} {m} (by norm_num) (by norm_num)) good_N{n}C{2*m+1}"
                          for m in range(2, q + 1))
        pf = f"by\n  interval_cases m\n{cases}"
    else:
        need += [(n, m) for m in range(2, q + 1)]
        cases = "\n".join(f"  · exact fun A hA hc => cycle_N{n}C{2*m+1} A hA hc" for m in range(2, q + 1))
        pf = f"by\n  interval_cases m\n{cases}"
    body.append(f"theorem stmt_{n} (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ {q}) : StmtAt {n} (2 * m + 1) :=\n  {pf}\n")
imp = ["import Erdos883.UpToN53", "import Erdos883.TreeCert4d", "import Erdos883.TreeCert4f"] + [f"import Erdos883.Certs3.N{n}C{2*m+1}" for n, m in need]
print("\n".join(imp))
print(f"""
/-!
# The main conjecture for all `n ≤ {N}` (agent L7)

`n ≤ 53`: `mainConjectureUpTo_53` (agent L2); `m = 1`: Theorem P. For `54 ≤ n ≤ {N}`, `2 ≤ m ≤ n/6`:
`stmt_n`, by induction on `n` with the lift lemmas of `Erdos883/TreeCert4d.lean`
(`lift_nonunit` when `2 ∣ n` or `3 ∣ n`, `lift_prime` when `n` is prime) and the search-tree
certificates `cycle_N<n>C<2m+1>` (`Erdos883/Certs3`) for the new length when `6 ∣ n` and for all
lengths when `n` is a composite number coprime to `6` ({len(need)} certificates).
-/

namespace Erdos883

theorem stmt_53 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 8) : StmtAt 53 (2 * m + 1) :=
  fun A hA hc => mainConjectureUpTo_53 53 le_rfl A hA hc m (by omega) hmn
""")
print("\n".join(body))
calls = "\n".join(f"  · exact stmt_{n} m (by omega) hmn A hA hc" for n in range(54, N + 1))
print(f"""theorem mainConjectureUpTo_{N} : MainConjectureUpTo {N} := by
  intro n hn A hA hc m hm hmn
  by_cases h53 : n ≤ 53
  · exact mainConjectureUpTo_53 n h53 A hA hc m hm hmn
  by_cases h1 : m = 1
  · subst h1; exact mainConjectureAt_one n A hA hc hmn
  interval_cases n
{calls}

end Erdos883""")
print("needed: " + " ".join(f"N{n}C{2*m+1}" for n, m in need), file=sys.stderr)
