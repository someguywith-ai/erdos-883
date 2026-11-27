import Erdos883.AsymBoxCertC2A30B0
import Erdos883.AsymBoxCertC2A30B1
import Erdos883.AsymBoxCertC2A30B2
import Erdos883.AsymBoxCertC2A30B3

/-! BoxCertificates (G5): plateau 2, column `ia = 30`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col30 : ∀ ib ic, ib ≤ 30 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 30 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r30_00 ic h3, r30_01 ic h3, r30_02 ic h3, r30_03 ic h3, r30_04 ic h3, r30_05 ic h3, r30_06 ic h3, r30_07 ic h3, r30_08 ic h3, r30_09 ic h3, r30_10 ic h3, r30_11 ic h3, r30_12 ic h3, r30_13 ic h3, r30_14 ic h3, r30_15 ic h3, r30_16 ic h3, r30_17 ic h3, r30_18 ic h3, r30_19 ic h3]

end Erdos883.AsymBoxCert.C2
