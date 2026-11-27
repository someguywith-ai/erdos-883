import Erdos883.AsymBoxCertC0A04B0

/-! BoxCertificates (G5): plateau 0, column `ia = 4`. -/

namespace Erdos883.AsymBoxCert.C0

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col04 : ∀ ib ic, ib ≤ 4 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP0 81578 256 34 (gbox 4 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r04_00 ic h3, r04_01 ic h3, r04_02 ic h3, r04_03 ic h3, r04_04 ic h3]

end Erdos883.AsymBoxCert.C0
