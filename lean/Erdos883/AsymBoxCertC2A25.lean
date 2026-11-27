import Erdos883.AsymBoxCertC2A25B0
import Erdos883.AsymBoxCertC2A25B1
import Erdos883.AsymBoxCertC2A25B2
import Erdos883.AsymBoxCertC2A25B3

/-! BoxCertificates (G5): plateau 2, column `ia = 25`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col25 : ∀ ib ic, ib ≤ 25 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 25 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r25_00 ic h3, r25_01 ic h3, r25_02 ic h3, r25_03 ic h3, r25_04 ic h3, r25_05 ic h3, r25_06 ic h3, r25_07 ic h3, r25_08 ic h3, r25_09 ic h3, r25_10 ic h3, r25_11 ic h3, r25_12 ic h3, r25_13 ic h3, r25_14 ic h3, r25_15 ic h3, r25_16 ic h3, r25_17 ic h3, r25_18 ic h3, r25_19 ic h3]

end Erdos883.AsymBoxCert.C2
