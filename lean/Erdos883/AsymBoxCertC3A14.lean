import Erdos883.AsymBoxCertC3A14B0
import Erdos883.AsymBoxCertC3A14B1
import Erdos883.AsymBoxCertC3A14B2

/-! BoxCertificates (G5): plateau 3, column `ia = 14`. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col14 : ∀ ib ic, ib ≤ 14 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP3 1616615 1024 66 (gbox 14 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r14_00 ic h3, r14_01 ic h3, r14_02 ic h3, r14_03 ic h3, r14_04 ic h3, r14_05 ic h3, r14_06 ic h3, r14_07 ic h3, r14_08 ic h3, r14_09 ic h3, r14_10 ic h3, r14_11 ic h3, r14_12 ic h3, r14_13 ic h3, r14_14 ic h3]

end Erdos883.AsymBoxCert.C3
