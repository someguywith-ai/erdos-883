import Erdos883.AsymBoxCertC4A19B0
import Erdos883.AsymBoxCertC4A19B1
import Erdos883.AsymBoxCertC4A19B2
import Erdos883.AsymBoxCertC4A19B3

/-! BoxCertificates (G5): plateau 4, column `ia = 19`. -/

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col19 : ∀ ib ic, ib ≤ 19 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP4 7159295 2048 66 (gbox 19 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r19_00 ic h3, r19_01 ic h3, r19_02 ic h3, r19_03 ic h3, r19_04 ic h3, r19_05 ic h3, r19_06 ic h3, r19_07 ic h3, r19_08 ic h3, r19_09 ic h3, r19_10 ic h3, r19_11 ic h3, r19_12 ic h3, r19_13 ic h3, r19_14 ic h3, r19_15 ic h3, r19_16 ic h3, r19_17 ic h3, r19_18 ic h3, r19_19 ic h3]

end Erdos883.AsymBoxCert.C4
