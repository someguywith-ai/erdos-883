# V10: mathematical sanity check (report text returned by the agent, saved by the coordinator)

**Verdict.** Nothing wrong was found with the claimed proof. No concern is above low severity.

## Statement
* `erdos883 : MainConjecture` is exactly Erdős #883 Question 1. It carries no extra hypothesis: no lower bound on n, no m ≥ 2, no |A| = f+1.
* `f n = n/2 + n/3 − n/6` uses floor division and equals the number of multiples of 2 or 3 up to n.
* `HasCycle` asks for an injective map into A whose cyclically consecutive values are coprime, so the vertices are distinct.
* m ≤ ⌊n/6⌋ is the same as cycle length ≤ n/3+1, the published range. Triangles (m = 1) are included.
* The axiom output in the v8 and v9 logs lists only the three standard axioms. This agent did not run Lean itself.
* A grep of the Lean files found no `sorry`, axiom declarations, `native_decide`, `unsafe`, custom macros, or kernel-skip options.

## Case coverage (`midReduction_holds`)
1. Shrink A to a subset of size exactly f(n)+1. A cycle in the subset is a cycle in A.
2. m = 1: Theorem P covers every n.
3. m ≥ 2: let k be the number of elements of A coprime to 6, and R the number of x ≤ n with x ≡ 3 (mod 6) missing from A.
   * n < 3k: `caseK`, a direct construction.
   * n < 6R: `caseR` reduces to n′ = 6⌊n/6⌋+2.
   * Otherwise, split on n:
     * n ≤ 4800: proved one n at a time. Each step is a certificate checked with `decide +kernel`, or `upTo_succ_nonunit`, which carries the result from n to n+1.
     * 4801 ≤ n < 81578: `iv_cover` places n in one of 7 intervals.
     * n ≥ 81578: the large-n argument (`AsymTop`).
   * Inside the last two ranges: if 120k < n, the small-κ regime applies. Otherwise `exists_box` puts the instance in a grid box, which goes to the strip regime or the box regime.

Every split is a closed `by_cases` or `omega`, so no range of n or m is left out. All 10 regime and certificate Props are discharged by proved theorems, and they are real claims rather than vacuous ones. Even a vacuous one could not make the result wrong, because the final type is `MainConjecture` and only the standard axioms are used.

## Brute force
The search is an exact C program. Numbers with the same prime factors have the same neighbours in the coprime graph, so counting per group covers every A.

* Every set A of size f(n)+1, for 6 ≤ n ≤ 50 and every m ≤ ⌊n/6⌋: 0 failures. The agent stopped at n = 51 for time.
* 468,131 near-extremal sets for 36 ≤ n ≤ 100: 0 failures. These were the multiples of 2 or 3 with a few elements swapped for numbers coprime to 6, plus sets containing nearly all even numbers.
* The checker matched element-by-element brute force on 13,225 random cases. It does report failures when they exist, for example 92 failing sets at n = 20 when |A| = f(n).

## Sharpness
* |A| = f(n) never forces an odd cycle, because the multiples of 2 or 3 have none. Checked for n < 200, and Lean also proves it.
* With every set checked for 6 ≤ n ≤ 42, m = ⌊n/6⌋+1 fails for every n ≡ 0, 1, 2 (mod 6) and holds for every n ≡ 3, 4, 5 (mod 6).
* So n/6 is the true limit for n ≡ 0, 1, 2 (mod 6). For n ≡ 3, 4, 5 (mod 6) the Lean bound is slightly weaker than the truth. That is harmless, because it matches the published "length ≤ n/3+1".

## Literature
* Search snippets, including a mirror of erdosproblems.com last verified January 2026, list #883 Question 1 as open.
* Erdős and Sárközy (Electron. J. Combin. 4(2) R8, 1997) proved the version with lengths up to cn, for large n.
* No disproof was found. A disproof would have pointed to a mismatched statement. The Lean version covers all n, which is stronger than the large-n form.
* The only surprise is that an open problem is claimed solved. That makes the kernel check and the axiom audit the evidence that matters.

## Concerns
* **Low:** the current status on erdosproblems.com could not be confirmed directly.
* **Low:** the brute force covers every set only up to n = 50, the chosen near-extremal families from 36 to 100, and nothing above 100.
* **Info:** the bound is not tight for n ≡ 3, 4, 5 (mod 6). This matches the published statement.

## Not checked
* The Lean kernel check itself; the agent did not re-run it.
* The primary sources: erdosproblems.com, combinatorics.org and the mirror site do not resolve from this sandbox, so the agent relied on search snippets.
* Every set for n > 50.

## Files
All files are in this directory:
* **Search programs:** `exh.c` (searches every set), `chk.c` (checks one set at a time), `cyc.py` (Python version)
* **Validation:** `validate.py`, `validate_c.py`
* **Near-extremal run:** `adversarial2.py`
* **Results:** `exh_main.txt` (every set, n ≤ 50), `exh_sharp.txt` (m = ⌊n/6⌋+1), `adv2_36_100.txt` (near-extremal sets)
