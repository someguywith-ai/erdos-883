import Erdos883.AsymBoxCertC4A12B0
import Erdos883.AsymBoxCertC4A12B1
import Erdos883.AsymBoxCertC4A12B2

/-! BoxCertificates (G5): plateau 4, column `ia = 12`. -/

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col12 : ∀ ib ic, ib ≤ 12 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP4 7159295 2048 66 (gbox 12 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r12_00 ic h3, r12_01 ic h3, r12_02 ic h3, r12_03 ic h3, r12_04 ic h3, r12_05 ic h3, r12_06 ic h3, r12_07 ic h3, r12_08 ic h3, r12_09 ic h3, r12_10 ic h3, r12_11 ic h3, r12_12 ic h3]

end Erdos883.AsymBoxCert.C4
