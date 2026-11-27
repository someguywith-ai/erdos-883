import Erdos883.AsymBoxCertC3A39B0
import Erdos883.AsymBoxCertC3A39B1
import Erdos883.AsymBoxCertC3A39B2
import Erdos883.AsymBoxCertC3A39B3

/-! BoxCertificates (G5): plateau 3, column `ia = 39`. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col39 : ∀ ib ic, ib ≤ 39 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP3 1616615 1024 66 (gbox 39 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r39_00 ic h3, r39_01 ic h3, r39_02 ic h3, r39_03 ic h3, r39_04 ic h3, r39_05 ic h3, r39_06 ic h3, r39_07 ic h3, r39_08 ic h3, r39_09 ic h3, r39_10 ic h3, r39_11 ic h3, r39_12 ic h3, r39_13 ic h3, r39_14 ic h3, r39_15 ic h3, r39_16 ic h3, r39_17 ic h3, r39_18 ic h3, r39_19 ic h3]

end Erdos883.AsymBoxCert.C3
