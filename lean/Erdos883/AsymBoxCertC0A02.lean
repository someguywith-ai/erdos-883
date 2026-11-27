import Erdos883.AsymBoxCertC0A02B0

/-! BoxCertificates (G5): plateau 0, column `ia = 2`. -/

namespace Erdos883.AsymBoxCert.C0

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col02 : ∀ ib ic, ib ≤ 2 → ib ≤ 19 → ic ≤ 19 →
    BoxP KP0 81578 256 34 (gbox 2 ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [r02_00 ic h3, r02_01 ic h3, r02_02 ic h3]

end Erdos883.AsymBoxCert.C0
