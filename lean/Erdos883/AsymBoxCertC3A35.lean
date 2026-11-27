import Erdos883.AsymBoxCertC3A35B0
import Erdos883.AsymBoxCertC3A35B1
import Erdos883.AsymBoxCertC3A35B2
import Erdos883.AsymBoxCertC3A35B3

/-! BoxCertificates (G5): plateau 3, column `ia = 35`. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col35 : ∀ ib ic, ib ≤ 35 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP3 1616615 1024 66 (gbox 35 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r35_00 ic h3, r35_01 ic h3, r35_02 ic h3, r35_03 ic h3, r35_04 ic h3, r35_05 ic h3, r35_06 ic h3, r35_07 ic h3, r35_08 ic h3, r35_09 ic h3, r35_10 ic h3, r35_11 ic h3, r35_12 ic h3, r35_13 ic h3, r35_14 ic h3, r35_15 ic h3, r35_16 ic h3, r35_17 ic h3, r35_18 ic h3, r35_19 ic h3]

end Erdos883.AsymBoxCert.C3
