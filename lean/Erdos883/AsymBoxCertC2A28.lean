import Erdos883.AsymBoxCertC2A28B0
import Erdos883.AsymBoxCertC2A28B1
import Erdos883.AsymBoxCertC2A28B2
import Erdos883.AsymBoxCertC2A28B3

/-! BoxCertificates (G5): plateau 2, column `ia = 28`. -/

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col28 : ∀ ib ic, ib ≤ 28 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP2 1113959 1024 34 (gbox 28 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r28_00 ic h3, r28_01 ic h3, r28_02 ic h3, r28_03 ic h3, r28_04 ic h3, r28_05 ic h3, r28_06 ic h3, r28_07 ic h3, r28_08 ic h3, r28_09 ic h3, r28_10 ic h3, r28_11 ic h3, r28_12 ic h3, r28_13 ic h3, r28_14 ic h3, r28_15 ic h3, r28_16 ic h3, r28_17 ic h3, r28_18 ic h3, r28_19 ic h3]

end Erdos883.AsymBoxCert.C2
