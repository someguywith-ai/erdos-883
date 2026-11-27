import Erdos883.AsymBoxCertC1A01B0

/-! BoxCertificates (G5): plateau 1, column `ia = 1`. -/

namespace Erdos883.AsymBoxCert.C1

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col01 : ∀ ib ic, ib ≤ 1 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP1 187891 512 34 (gbox 1 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r01_00 ic h3, r01_01 ic h3]

end Erdos883.AsymBoxCert.C1
