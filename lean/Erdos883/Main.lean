import Erdos883.Defs
import Erdos883.TheoremP
import Erdos883.Bridge
import Erdos883.Domination
import Erdos883.Sieve
import Erdos883.SieveW
import Erdos883.UpToN84
import Erdos883.CnMain
import Erdos883.CnMainX

/-!
# Erdős #883: summary of what is formally proved

All statements refer to the definitions in `Erdos883/Defs.lean`:
`f n = n/2 + n/3 - n/6`, `HasCycle A k` (an injective `c : Fin k → ℕ` with values in `A` and
`c i` coprime to `c (i+1 mod k)`), and `MainConjecture` (Erdős #883, Question 1): for every `n`,
every `A ⊆ [1,n]` with `|A| > f n`, and every `1 ≤ m ≤ n/6`, `A` contains an odd cycle `C_{2m+1}`
in its coprime graph.

**The full theorem is `Erdos883.erdos883 : MainConjecture` in `Erdos883/Final.lean`.**
This file only collects the small-`n` and special-case theorems that the full proof uses.

## Proved here (no `sorry`, no `native_decide`, axioms `propext`, `Classical.choice`, `Quot.sound`)

* `erdos883_upTo_4800`, `erdos883_upTo_10000`: the conjecture for every `n ≤ 4800` (resp. `10000`)
  and every `m`, by kernel-checked `C(n)` certificates (`CnCerts/`, `CnCertsX/`), the search-tree
  certificates for `n ≤ 53` (`UpToN53`) and the lifting argument `CnLift`.
  `erdos883_upTo_600` and `erdos883_upTo_1700` are kept for reference.
* `erdos883_upTo_84_independent`: the conjecture for `n ≤ 84` by search-tree certificates only
  (`UpToN84`), an independent cross-check.
* `erdos883_triangle`: the case `m = 1` (triangles) for every `n` (Theorem P).
* `erdos883_proved`: the combination of the two: `n ≤ 4800` or `m = 1`.
* `erdos883_of_supplies`: an older conditional reduction, kept for reference; it is not used by
  the final proof.

The cases `n > 4800`, `m ≥ 2` are handled by the mid-range (`Mid*`) and asymptotic (`Asym*`)
developments and assembled in `MidFinal.lean`, `AsymBoxT10.lean` and `Final.lean`.
-/

namespace Erdos883

/-- Erdős #883 for all `n ≤ 600` (every `m`). -/
theorem erdos883_upTo_600 : MainConjectureUpTo 600 := Cn.mainConjectureUpTo_600

/-- Erdős #883 for all `n ≤ 1700` (every `m`). -/
theorem erdos883_upTo_1700 : MainConjectureUpTo 1700 := Cn.mainConjectureUpTo_1700

/-- Erdős #883 for all `n ≤ 4800` (every `m`). -/
theorem erdos883_upTo_4800 : MainConjectureUpTo 4800 := Cn.mainConjectureUpTo_4800

/-- Erdős #883 for all `n ≤ 10000` (every `m`), by the same direct C(n) certificates (L11). -/
theorem erdos883_upTo_10000 : MainConjectureUpTo 10000 := Cn.mainConjectureUpTo_10000

/-- Erdős #883 for `m = 1` (triangles), every `n` (Theorem P). -/
theorem erdos883_triangle : MainConjectureAt 1 := mainConjectureAt_one

/-- Erdős #883 for all `n ≤ 84`, by search-tree certificates alone (independent of `C(n)`). -/
theorem erdos883_upTo_84_independent : MainConjectureUpTo 84 := mainConjectureUpTo_84

/-- Conditional: the supply condition for all `n`, `A`, `m` implies the full conjecture. -/
theorem erdos883_of_supplies (h : ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
    f n < A.card → ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 → Assembly.Supplies A m) : MainConjecture :=
  Assembly.mainConjecture_of_supplies' h

/-- **Combined statement.** For all `n`, `A ⊆ [1,n]` with `|A| > f n`, and `1 ≤ m ≤ n/6`:
if `n ≤ 4800` or `m = 1`, then `A` contains an odd cycle of length `2m+1`. -/
theorem erdos883_proved (n : ℕ) (A : Finset ℕ) (m : ℕ) (hA : A ⊆ Finset.Icc 1 n)
    (hc : f n < A.card) (hm : 1 ≤ m) (hmn : m ≤ n / 6) (h : n ≤ 4800 ∨ m = 1) :
    HasCycle A (2 * m + 1) := by
  rcases h with h | rfl
  · exact erdos883_upTo_4800 n h A hA hc m hm hmn
  · exact erdos883_triangle n A hA hc hmn

end Erdos883
