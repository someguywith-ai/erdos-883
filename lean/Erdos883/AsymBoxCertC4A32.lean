import Erdos883.AsymBoxCertC4A32B0
import Erdos883.AsymBoxCertC4A32B1
import Erdos883.AsymBoxCertC4A32B2
import Erdos883.AsymBoxCertC4A32B3

/-! BoxCertificates (G5): plateau 4, column `ia = 32`. -/

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col32 : ∀ ib ic, ib ≤ 32 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP4 7159295 2048 66 (gbox 32 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r32_00 ic h3, r32_01 ic h3, r32_02 ic h3, r32_03 ic h3, r32_04 ic h3, r32_05 ic h3, r32_06 ic h3, r32_07 ic h3, r32_08 ic h3, r32_09 ic h3, r32_10 ic h3, r32_11 ic h3, r32_12 ic h3, r32_13 ic h3, r32_14 ic h3, r32_15 ic h3, r32_16 ic h3, r32_17 ic h3, r32_18 ic h3, r32_19 ic h3]

end Erdos883.AsymBoxCert.C4
