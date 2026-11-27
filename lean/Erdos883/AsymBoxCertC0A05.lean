import Erdos883.AsymBoxCertC0A05B0
import Erdos883.AsymBoxCertC0A05B1

/-! BoxCertificates (G5): plateau 0, column `ia = 5`. -/

namespace Erdos883.AsymBoxCert.C0

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col05 : ∀ ib ic, ib ≤ 5 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP0 81578 256 34 (gbox 5 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r05_00 ic h3, r05_01 ic h3, r05_02 ic h3, r05_03 ic h3, r05_04 ic h3, r05_05 ic h3]

end Erdos883.AsymBoxCert.C0
