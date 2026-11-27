import Erdos883.AsymBoxCertC3A16B0
import Erdos883.AsymBoxCertC3A16B1
import Erdos883.AsymBoxCertC3A16B2
import Erdos883.AsymBoxCertC3A16B3

/-! BoxCertificates (G5): plateau 3, column `ia = 16`. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col16 : ∀ ib ic, ib ≤ 16 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP3 1616615 1024 66 (gbox 16 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r16_00 ic h3, r16_01 ic h3, r16_02 ic h3, r16_03 ic h3, r16_04 ic h3, r16_05 ic h3, r16_06 ic h3, r16_07 ic h3, r16_08 ic h3, r16_09 ic h3, r16_10 ic h3, r16_11 ic h3, r16_12 ic h3, r16_13 ic h3, r16_14 ic h3, r16_15 ic h3, r16_16 ic h3]

end Erdos883.AsymBoxCert.C3
