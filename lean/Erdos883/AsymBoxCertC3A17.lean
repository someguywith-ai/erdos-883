import Erdos883.AsymBoxCertC3A17B0
import Erdos883.AsymBoxCertC3A17B1
import Erdos883.AsymBoxCertC3A17B2
import Erdos883.AsymBoxCertC3A17B3

/-! BoxCertificates (G5): plateau 3, column `ia = 17`. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col17 : ∀ ib ic, ib ≤ 17 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP3 1616615 1024 66 (gbox 17 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r17_00 ic h3, r17_01 ic h3, r17_02 ic h3, r17_03 ic h3, r17_04 ic h3, r17_05 ic h3, r17_06 ic h3, r17_07 ic h3, r17_08 ic h3, r17_09 ic h3, r17_10 ic h3, r17_11 ic h3, r17_12 ic h3, r17_13 ic h3, r17_14 ic h3, r17_15 ic h3, r17_16 ic h3, r17_17 ic h3]

end Erdos883.AsymBoxCert.C3
