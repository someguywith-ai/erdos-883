import Erdos883.AsymBoxCertC3A29B0
import Erdos883.AsymBoxCertC3A29B1
import Erdos883.AsymBoxCertC3A29B2
import Erdos883.AsymBoxCertC3A29B3

/-! BoxCertificates (G5): plateau 3, column `ia = 29`. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col29 : ∀ ib ic, ib ≤ 29 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP3 1616615 1024 66 (gbox 29 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r29_00 ic h3, r29_01 ic h3, r29_02 ic h3, r29_03 ic h3, r29_04 ic h3, r29_05 ic h3, r29_06 ic h3, r29_07 ic h3, r29_08 ic h3, r29_09 ic h3, r29_10 ic h3, r29_11 ic h3, r29_12 ic h3, r29_13 ic h3, r29_14 ic h3, r29_15 ic h3, r29_16 ic h3, r29_17 ic h3, r29_18 ic h3, r29_19 ic h3]

end Erdos883.AsymBoxCert.C3
