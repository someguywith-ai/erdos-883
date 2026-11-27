import Erdos883.AsymBoxCertC3A36B0
import Erdos883.AsymBoxCertC3A36B1
import Erdos883.AsymBoxCertC3A36B2
import Erdos883.AsymBoxCertC3A36B3

/-! BoxCertificates (G5): plateau 3, column `ia = 36`. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col36 : ∀ ib ic, ib ≤ 36 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP3 1616615 1024 66 (gbox 36 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r36_00 ic h3, r36_01 ic h3, r36_02 ic h3, r36_03 ic h3, r36_04 ic h3, r36_05 ic h3, r36_06 ic h3, r36_07 ic h3, r36_08 ic h3, r36_09 ic h3, r36_10 ic h3, r36_11 ic h3, r36_12 ic h3, r36_13 ic h3, r36_14 ic h3, r36_15 ic h3, r36_16 ic h3, r36_17 ic h3, r36_18 ic h3, r36_19 ic h3]

end Erdos883.AsymBoxCert.C3
