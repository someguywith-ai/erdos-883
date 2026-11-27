import Erdos883.AsymBoxCertC2A20B0
import Erdos883.AsymBoxCertC2A20B1
import Erdos883.AsymBoxCertC2A20B2
import Erdos883.AsymBoxCertC2A20B3

/-! BoxCertificates (G5): plateau 2, column `ia = 20`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col20 : ∀ ib ic, ib ≤ 20 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 20 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r20_00 ic h3, r20_01 ic h3, r20_02 ic h3, r20_03 ic h3, r20_04 ic h3, r20_05 ic h3, r20_06 ic h3, r20_07 ic h3, r20_08 ic h3, r20_09 ic h3, r20_10 ic h3, r20_11 ic h3, r20_12 ic h3, r20_13 ic h3, r20_14 ic h3, r20_15 ic h3, r20_16 ic h3, r20_17 ic h3, r20_18 ic h3, r20_19 ic h3]

end Erdos883.AsymBoxCert.C2
