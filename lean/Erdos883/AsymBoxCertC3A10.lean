import Erdos883.AsymBoxCertC3A10B0
import Erdos883.AsymBoxCertC3A10B1
import Erdos883.AsymBoxCertC3A10B2

/-! BoxCertificates (G5): plateau 3, column `ia = 10`. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col10 : ∀ ib ic, ib ≤ 10 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP3 1616615 1024 66 (gbox 10 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r10_00 ic h3, r10_01 ic h3, r10_02 ic h3, r10_03 ic h3, r10_04 ic h3, r10_05 ic h3, r10_06 ic h3, r10_07 ic h3, r10_08 ic h3, r10_09 ic h3, r10_10 ic h3]

end Erdos883.AsymBoxCert.C3
