import Erdos883.AsymBoxCertP2
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 2 (`nref = 1113959`), column
`ia = 15`, rows `ib = 15..15`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s15_15_0 : segOK KP2 1113959 1024 34 TU2 TT2 15 15 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_15_1 : segOK KP2 1113959 1024 34 TU2 TT2 15 15 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_15_2 : segOK KP2 1113959 1024 34 TU2 TT2 15 15 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 9, true)] = true := by
  decide +kernel

theorem s15_15_3 : segOK KP2 1113959 1024 34 TU2 TT2 15 15 15
    [(50, Kind.UU, 8, true), (50, Kind.UU, 8, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r15_15 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 15 15 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s15_15_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_15_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_15_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_15_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C2
