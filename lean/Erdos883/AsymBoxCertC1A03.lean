import Erdos883.AsymBoxCertC1A03B0

/-! BoxCertificates (G5): plateau 1, column `ia = 3`. -/

namespace Erdos883.AsymBoxCert.C1

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col03 : ∀ ib ic, ib ≤ 3 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP1 187891 512 34 (gbox 3 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r03_00 ic h3, r03_01 ic h3, r03_02 ic h3, r03_03 ic h3]

end Erdos883.AsymBoxCert.C1
