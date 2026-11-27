import Erdos883.AsymBoxCertC4A34B0
import Erdos883.AsymBoxCertC4A34B1
import Erdos883.AsymBoxCertC4A34B2
import Erdos883.AsymBoxCertC4A34B3

/-! BoxCertificates (G5): plateau 4, column `ia = 34`. -/

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col34 : ∀ ib ic, ib ≤ 34 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP4 7159295 2048 66 (gbox 34 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r34_00 ic h3, r34_01 ic h3, r34_02 ic h3, r34_03 ic h3, r34_04 ic h3, r34_05 ic h3, r34_06 ic h3, r34_07 ic h3, r34_08 ic h3, r34_09 ic h3, r34_10 ic h3, r34_11 ic h3, r34_12 ic h3, r34_13 ic h3, r34_14 ic h3, r34_15 ic h3, r34_16 ic h3, r34_17 ic h3, r34_18 ic h3, r34_19 ic h3]

end Erdos883.AsymBoxCert.C4
