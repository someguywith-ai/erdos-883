import Erdos883.AsymBoxCertC2A22B0
import Erdos883.AsymBoxCertC2A22B1
import Erdos883.AsymBoxCertC2A22B2
import Erdos883.AsymBoxCertC2A22B3

/-! BoxCertificates (G5): plateau 2, column `ia = 22`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col22 : ∀ ib ic, ib ≤ 22 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 22 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r22_00 ic h3, r22_01 ic h3, r22_02 ic h3, r22_03 ic h3, r22_04 ic h3, r22_05 ic h3, r22_06 ic h3, r22_07 ic h3, r22_08 ic h3, r22_09 ic h3, r22_10 ic h3, r22_11 ic h3, r22_12 ic h3, r22_13 ic h3, r22_14 ic h3, r22_15 ic h3, r22_16 ic h3, r22_17 ic h3, r22_18 ic h3, r22_19 ic h3]

end Erdos883.AsymBoxCert.C2
