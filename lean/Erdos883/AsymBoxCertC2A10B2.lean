import Erdos883.AsymBoxCertP2
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 2 (`nref = 1113959`), column
`ia = 10`, rows `ib = 10..10`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s10_10_0 : segOK KP2 1113959 1024 34 TU2 TT2 10 10 0
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_10_1 : segOK KP2 1113959 1024 34 TU2 TT2 10 10 5
    [(50, Kind.TU, 11, false), (50, Kind.TU, 11, false), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_10_2 : segOK KP2 1113959 1024 34 TU2 TT2 10 10 10
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s10_10_3 : segOK KP2 1113959 1024 34 TU2 TT2 10 10 15
    [(50, Kind.TU, 10, true), (50, Kind.TU, 8, true), (50, Kind.TU, 6, true), (50, Kind.TU, 12, true), (50, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r10_10 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 10 10 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s10_10_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s10_10_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s10_10_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s10_10_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C2
