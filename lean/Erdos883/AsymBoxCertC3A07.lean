import Erdos883.AsymBoxCertC3A07B0
import Erdos883.AsymBoxCertC3A07B1

/-! BoxCertificates (G5): plateau 3, column `ia = 7`. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col07 : ∀ ib ic, ib ≤ 7 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP3 1616615 1024 66 (gbox 7 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r07_00 ic h3, r07_01 ic h3, r07_02 ic h3, r07_03 ic h3, r07_04 ic h3, r07_05 ic h3, r07_06 ic h3, r07_07 ic h3]

end Erdos883.AsymBoxCert.C3
