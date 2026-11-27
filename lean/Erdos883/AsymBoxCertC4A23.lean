import Erdos883.AsymBoxCertC4A23B0
import Erdos883.AsymBoxCertC4A23B1
import Erdos883.AsymBoxCertC4A23B2
import Erdos883.AsymBoxCertC4A23B3

/-! BoxCertificates (G5): plateau 4, column `ia = 23`. -/

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col23 : ∀ ib ic, ib ≤ 23 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP4 7159295 2048 66 (gbox 23 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r23_00 ic h3, r23_01 ic h3, r23_02 ic h3, r23_03 ic h3, r23_04 ic h3, r23_05 ic h3, r23_06 ic h3, r23_07 ic h3, r23_08 ic h3, r23_09 ic h3, r23_10 ic h3, r23_11 ic h3, r23_12 ic h3, r23_13 ic h3, r23_14 ic h3, r23_15 ic h3, r23_16 ic h3, r23_17 ic h3, r23_18 ic h3, r23_19 ic h3]

end Erdos883.AsymBoxCert.C4
