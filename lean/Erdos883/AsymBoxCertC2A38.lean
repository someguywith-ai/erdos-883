import Erdos883.AsymBoxCertC2A38B0
import Erdos883.AsymBoxCertC2A38B1
import Erdos883.AsymBoxCertC2A38B2
import Erdos883.AsymBoxCertC2A38B3

/-! BoxCertificates (G5): plateau 2, column `ia = 38`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col38 : ∀ ib ic, ib ≤ 38 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 38 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r38_00 ic h3, r38_01 ic h3, r38_02 ic h3, r38_03 ic h3, r38_04 ic h3, r38_05 ic h3, r38_06 ic h3, r38_07 ic h3, r38_08 ic h3, r38_09 ic h3, r38_10 ic h3, r38_11 ic h3, r38_12 ic h3, r38_13 ic h3, r38_14 ic h3, r38_15 ic h3, r38_16 ic h3, r38_17 ic h3, r38_18 ic h3, r38_19 ic h3]

end Erdos883.AsymBoxCert.C2
