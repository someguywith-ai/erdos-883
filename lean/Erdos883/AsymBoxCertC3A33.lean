import Erdos883.AsymBoxCertC3A33B0
import Erdos883.AsymBoxCertC3A33B1
import Erdos883.AsymBoxCertC3A33B2
import Erdos883.AsymBoxCertC3A33B3

/-! BoxCertificates (G5): plateau 3, column `ia = 33`. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col33 : ∀ ib ic, ib ≤ 33 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP3 1616615 1024 66 (gbox 33 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r33_00 ic h3, r33_01 ic h3, r33_02 ic h3, r33_03 ic h3, r33_04 ic h3, r33_05 ic h3, r33_06 ic h3, r33_07 ic h3, r33_08 ic h3, r33_09 ic h3, r33_10 ic h3, r33_11 ic h3, r33_12 ic h3, r33_13 ic h3, r33_14 ic h3, r33_15 ic h3, r33_16 ic h3, r33_17 ic h3, r33_18 ic h3, r33_19 ic h3]

end Erdos883.AsymBoxCert.C3
