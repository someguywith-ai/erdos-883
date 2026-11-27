import Erdos883.AsymBoxCertC4A37B0
import Erdos883.AsymBoxCertC4A37B1
import Erdos883.AsymBoxCertC4A37B2
import Erdos883.AsymBoxCertC4A37B3

/-! BoxCertificates (G5): plateau 4, column `ia = 37`. -/

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col37 : ∀ ib ic, ib ≤ 37 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP4 7159295 2048 66 (gbox 37 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r37_00 ic h3, r37_01 ic h3, r37_02 ic h3, r37_03 ic h3, r37_04 ic h3, r37_05 ic h3, r37_06 ic h3, r37_07 ic h3, r37_08 ic h3, r37_09 ic h3, r37_10 ic h3, r37_11 ic h3, r37_12 ic h3, r37_13 ic h3, r37_14 ic h3, r37_15 ic h3, r37_16 ic h3, r37_17 ic h3, r37_18 ic h3, r37_19 ic h3]

end Erdos883.AsymBoxCert.C4
