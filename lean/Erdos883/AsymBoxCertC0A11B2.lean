import Erdos883.AsymBoxCertP0
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 0 (`nref = 81578`), column
`ia = 11`, rows `ib = 10..11`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C0

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s11_10_0 : segOK KP0 81578 256 34 TU0 TT0 11 10 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s11_10_1 : segOK KP0 81578 256 34 TU0 TT0 11 10 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.TU, 10, true), (50, Kind.TU, 9, false), (50, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem s11_10_2 : segOK KP0 81578 256 34 TU0 TT0 11 10 10
    [(50, Kind.TU, 7, true), (50, Kind.TU, 7, true), (50, Kind.UU, 6, true), (50, Kind.UU, 6, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s11_10_3 : segOK KP0 81578 256 34 TU0 TT0 11 10 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_10 : ∀ ic, ic ≤ 19 → BoxP KP0 81578 256 34 (gbox 11 10 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat0_ok s11_10_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s11_10_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s11_10_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s11_10_3 (n := 5) rfl ic h.1 (by omega)

theorem s11_11_0 : segOK KP0 81578 256 34 TU0 TT0 11 11 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s11_11_1 : segOK KP0 81578 256 34 TU0 TT0 11 11 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.TU, 10, false), (50, Kind.TU, 9, true)] = true := by
  decide +kernel

theorem s11_11_2 : segOK KP0 81578 256 34 TU0 TT0 11 11 10
    [(50, Kind.TU, 7, true), (50, Kind.UU, 7, false), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s11_11_3 : segOK KP0 81578 256 34 TU0 TT0 11 11 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r11_11 : ∀ ic, ic ≤ 19 → BoxP KP0 81578 256 34 (gbox 11 11 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat0_ok s11_11_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s11_11_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s11_11_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s11_11_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C0
