import Erdos883.AsymBoxCertC2A13B0
import Erdos883.AsymBoxCertC2A13B1
import Erdos883.AsymBoxCertC2A13B2

/-! BoxCertificates (G5): plateau 2, column `ia = 13`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col13 : ∀ ib ic, ib ≤ 13 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 13 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r13_00 ic h3, r13_01 ic h3, r13_02 ic h3, r13_03 ic h3, r13_04 ic h3, r13_05 ic h3, r13_06 ic h3, r13_07 ic h3, r13_08 ic h3, r13_09 ic h3, r13_10 ic h3, r13_11 ic h3, r13_12 ic h3, r13_13 ic h3]

end Erdos883.AsymBoxCert.C2
