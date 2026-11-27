import Erdos883.AsymBoxCertC2A26B0
import Erdos883.AsymBoxCertC2A26B1
import Erdos883.AsymBoxCertC2A26B2
import Erdos883.AsymBoxCertC2A26B3

/-! BoxCertificates (G5): plateau 2, column `ia = 26`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col26 : ∀ ib ic, ib ≤ 26 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 26 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r26_00 ic h3, r26_01 ic h3, r26_02 ic h3, r26_03 ic h3, r26_04 ic h3, r26_05 ic h3, r26_06 ic h3, r26_07 ic h3, r26_08 ic h3, r26_09 ic h3, r26_10 ic h3, r26_11 ic h3, r26_12 ic h3, r26_13 ic h3, r26_14 ic h3, r26_15 ic h3, r26_16 ic h3, r26_17 ic h3, r26_18 ic h3, r26_19 ic h3]

end Erdos883.AsymBoxCert.C2
