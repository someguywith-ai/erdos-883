import Erdos883.AsymBoxCertC2A31B0
import Erdos883.AsymBoxCertC2A31B1
import Erdos883.AsymBoxCertC2A31B2
import Erdos883.AsymBoxCertC2A31B3

/-! BoxCertificates (G5): plateau 2, column `ia = 31`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col31 : ∀ ib ic, ib ≤ 31 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 31 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r31_00 ic h3, r31_01 ic h3, r31_02 ic h3, r31_03 ic h3, r31_04 ic h3, r31_05 ic h3, r31_06 ic h3, r31_07 ic h3, r31_08 ic h3, r31_09 ic h3, r31_10 ic h3, r31_11 ic h3, r31_12 ic h3, r31_13 ic h3, r31_14 ic h3, r31_15 ic h3, r31_16 ic h3, r31_17 ic h3, r31_18 ic h3, r31_19 ic h3]

end Erdos883.AsymBoxCert.C2
