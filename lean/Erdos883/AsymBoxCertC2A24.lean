import Erdos883.AsymBoxCertC2A24B0
import Erdos883.AsymBoxCertC2A24B1
import Erdos883.AsymBoxCertC2A24B2
import Erdos883.AsymBoxCertC2A24B3

/-! BoxCertificates (G5): plateau 2, column `ia = 24`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col24 : ∀ ib ic, ib ≤ 24 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 24 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r24_00 ic h3, r24_01 ic h3, r24_02 ic h3, r24_03 ic h3, r24_04 ic h3, r24_05 ic h3, r24_06 ic h3, r24_07 ic h3, r24_08 ic h3, r24_09 ic h3, r24_10 ic h3, r24_11 ic h3, r24_12 ic h3, r24_13 ic h3, r24_14 ic h3, r24_15 ic h3, r24_16 ic h3, r24_17 ic h3, r24_18 ic h3, r24_19 ic h3]

end Erdos883.AsymBoxCert.C2
