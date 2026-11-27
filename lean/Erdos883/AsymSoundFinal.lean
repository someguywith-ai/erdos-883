import Erdos883.AsymSoundKTop
import Erdos883.AsymSoundStripFinal
import Erdos883.AsymBoundary

/-!
# Asymptotic soundness (G1): what remains of `RegimeSmallKappa` and `RegimeStrip`

Both regimes are proved for `81578 ≤ n < P7 = 37,182,145` (`regimeSmallKappa_lt_P7`,
`regimeStrip_lt_P7`). What remains are their restrictions to `n ≥ P7`, where vertices with
`ρ < 1/2` exist (Theorem Z2 of O3, manuscript §`sec:z2`):

* `RegimeSmallKappaTail`, `RegimeStripTail` (exact statements below);
* `regimeSmallKappa_of_tail`, `regimeStrip_of_tail` : the full regimes from the tails;
* `asymTop_of_tails` : `AsymTop` from the two tails, `BoxCertificates` and `BoxSound`.
-/

namespace Erdos883.AsymSound

open Erdos883.Asym

/-- Small `κ` for `n ≥ P7` (open). -/
def RegimeSmallKappaTail : Prop :=
  ∀ n, P7 ≤ n → ∀ A m, Inst n A m → 120 * kA A < n → HasCycle A (2 * m + 1)

/-- Strip boxes for `n ≥ P7` (open). -/
def RegimeStripTail : Prop :=
  ∀ n, P7 ≤ n → ∀ A m, Inst n A m → ∀ ia ib ic, GridBox ia ib ic → StripBox ia ib ic →
    InBox n A m ia ib ic → HasCycle A (2 * m + 1)

theorem regimeSmallKappa_of_tail (h : RegimeSmallKappaTail) : RegimeSmallKappa := by
  intro n hn A m hI hk
  by_cases hP : n < P7
  · exact regimeSmallKappa_lt_P7 n hn hP A m hI hk
  · exact h n (not_lt.1 hP) A m hI hk

theorem regimeStrip_of_tail (h : RegimeStripTail) : RegimeStrip := by
  intro n hn A m hI ia ib ic hG hS hB
  by_cases hP : n < P7
  · exact regimeStrip_lt_P7 n hn hP A m hI ia ib ic hG hS hB
  · exact h n (not_lt.1 hP) A m hI ia ib ic hG hS hB

/-- **`AsymTop` from the two tails and the box Props.** -/
theorem asymTop_of_tails (hK : RegimeSmallKappaTail) (hS : RegimeStripTail)
    (hcert : BoxCertificates) (hsound : BoxSound) : AsymTop :=
  asymTop_of_remaining' (regimeSmallKappa_of_tail hK) (regimeStrip_of_tail hS) hcert hsound

end Erdos883.AsymSound
