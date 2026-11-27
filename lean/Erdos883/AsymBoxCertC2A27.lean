import Erdos883.AsymBoxCertC2A27B0
import Erdos883.AsymBoxCertC2A27B1
import Erdos883.AsymBoxCertC2A27B2
import Erdos883.AsymBoxCertC2A27B3

/-! BoxCertificates (G5): plateau 2, column `ia = 27`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col27 : ∀ ib ic, ib ≤ 27 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 27 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r27_00 ic h3, r27_01 ic h3, r27_02 ic h3, r27_03 ic h3, r27_04 ic h3, r27_05 ic h3, r27_06 ic h3, r27_07 ic h3, r27_08 ic h3, r27_09 ic h3, r27_10 ic h3, r27_11 ic h3, r27_12 ic h3, r27_13 ic h3, r27_14 ic h3, r27_15 ic h3, r27_16 ic h3, r27_17 ic h3, r27_18 ic h3, r27_19 ic h3]

end Erdos883.AsymBoxCert.C2
