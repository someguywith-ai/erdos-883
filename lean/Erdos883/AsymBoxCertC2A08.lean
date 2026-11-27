import Erdos883.AsymBoxCertC2A08B0
import Erdos883.AsymBoxCertC2A08B1

/-! BoxCertificates (G5): plateau 2, column `ia = 8`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col08 : ∀ ib ic, ib ≤ 8 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 8 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r08_00 ic h3, r08_01 ic h3, r08_02 ic h3, r08_03 ic h3, r08_04 ic h3, r08_05 ic h3, r08_06 ic h3, r08_07 ic h3, r08_08 ic h3]

end Erdos883.AsymBoxCert.C2
