import Erdos883.AsymBoxCertC4A21B0
import Erdos883.AsymBoxCertC4A21B1
import Erdos883.AsymBoxCertC4A21B2
import Erdos883.AsymBoxCertC4A21B3

/-! BoxCertificates (G5): plateau 4, column `ia = 21`. -/

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col21 : ∀ ib ic, ib ≤ 21 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP4 7159295 2048 66 (gbox 21 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r21_00 ic h3, r21_01 ic h3, r21_02 ic h3, r21_03 ic h3, r21_04 ic h3, r21_05 ic h3, r21_06 ic h3, r21_07 ic h3, r21_08 ic h3, r21_09 ic h3, r21_10 ic h3, r21_11 ic h3, r21_12 ic h3, r21_13 ic h3, r21_14 ic h3, r21_15 ic h3, r21_16 ic h3, r21_17 ic h3, r21_18 ic h3, r21_19 ic h3]

end Erdos883.AsymBoxCert.C4
