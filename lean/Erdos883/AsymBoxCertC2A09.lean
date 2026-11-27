import Erdos883.AsymBoxCertC2A09B0
import Erdos883.AsymBoxCertC2A09B1

/-! BoxCertificates (G5): plateau 2, column `ia = 9`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col09 : ∀ ib ic, ib ≤ 9 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 9 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r09_00 ic h3, r09_01 ic h3, r09_02 ic h3, r09_03 ic h3, r09_04 ic h3, r09_05 ic h3, r09_06 ic h3, r09_07 ic h3, r09_08 ic h3, r09_09 ic h3]

end Erdos883.AsymBoxCert.C2
