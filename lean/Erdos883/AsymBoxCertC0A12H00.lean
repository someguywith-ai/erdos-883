import Erdos883.AsymBoxCertP0

/-! BoxCertificates (G5): the single heavy box `(12, 0, 19)/20` of plateau 0 (`M = 400`;
~36 s, ~5.4 GB anonymous memory in the kernel — isolated so that it can be scheduled alone). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C0

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s12_00_4 : segOK KP0 81578 256 34 TU0 TT0 12 0 19
    [(400, Kind.UU, 3, true)] = true := by
  decide +kernel

end Erdos883.AsymBoxCert.C0
