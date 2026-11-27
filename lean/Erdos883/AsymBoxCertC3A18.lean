import Erdos883.AsymBoxCertC3A18B0
import Erdos883.AsymBoxCertC3A18B1
import Erdos883.AsymBoxCertC3A18B2
import Erdos883.AsymBoxCertC3A18B3

/-! BoxCertificates (G5): plateau 3, column `ia = 18`. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col18 : ∀ ib ic, ib ≤ 18 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP3 1616615 1024 66 (gbox 18 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r18_00 ic h3, r18_01 ic h3, r18_02 ic h3, r18_03 ic h3, r18_04 ic h3, r18_05 ic h3, r18_06 ic h3, r18_07 ic h3, r18_08 ic h3, r18_09 ic h3, r18_10 ic h3, r18_11 ic h3, r18_12 ic h3, r18_13 ic h3, r18_14 ic h3, r18_15 ic h3, r18_16 ic h3, r18_17 ic h3, r18_18 ic h3]

end Erdos883.AsymBoxCert.C3
