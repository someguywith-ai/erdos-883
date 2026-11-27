import Erdos883.AsymBoxCertC4A11B0
import Erdos883.AsymBoxCertC4A11B1
import Erdos883.AsymBoxCertC4A11B2

/-! BoxCertificates (G5): plateau 4, column `ia = 11`. -/

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col11 : ∀ ib ic, ib ≤ 11 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP4 7159295 2048 66 (gbox 11 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r11_00 ic h3, r11_01 ic h3, r11_02 ic h3, r11_03 ic h3, r11_04 ic h3, r11_05 ic h3, r11_06 ic h3, r11_07 ic h3, r11_08 ic h3, r11_09 ic h3, r11_10 ic h3, r11_11 ic h3]

end Erdos883.AsymBoxCert.C4
