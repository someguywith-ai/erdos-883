import Erdos883.AsymBoxCertC3A06B0
import Erdos883.AsymBoxCertC3A06B1

/-! BoxCertificates (G5): plateau 3, column `ia = 6`. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col06 : ∀ ib ic, ib ≤ 6 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP3 1616615 1024 66 (gbox 6 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r06_00 ic h3, r06_01 ic h3, r06_02 ic h3, r06_03 ic h3, r06_04 ic h3, r06_05 ic h3, r06_06 ic h3]

end Erdos883.AsymBoxCert.C3
