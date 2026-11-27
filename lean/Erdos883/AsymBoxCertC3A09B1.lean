import Erdos883.AsymBoxCertP3
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 3 (`nref = 1616615`), column
`ia = 9`, rows `ib = 5..9`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s09_05_0 : segOK KP3 1616615 1024 66 TU3 TT3 9 5 0
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s09_05_1 : segOK KP3 1616615 1024 66 TU3 TT3 9 5 5
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s09_05_2 : segOK KP3 1616615 1024 66 TU3 TT3 9 5 10
    [(50, Kind.TU, 11, true), (50, Kind.TU, 12, true), (50, Kind.TU, 12, true), (50, Kind.TU, 10, true), (50, Kind.TU, 9, true)] = true := by
  decide +kernel

theorem s09_05_3 : segOK KP3 1616615 1024 66 TU3 TT3 9 5 15
    [(50, Kind.TU, 9, true), (50, Kind.TU, 9, true), (50, Kind.TU, 8, true), (50, Kind.TU, 7, false), (50, Kind.TU, 6, true)] = true := by
  decide +kernel

theorem r09_05 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 9 5 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s09_05_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_05_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_05_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_05_3 (n := 5) rfl ic h.1 (by omega)

theorem s09_06_0 : segOK KP3 1616615 1024 66 TU3 TT3 9 6 0
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s09_06_1 : segOK KP3 1616615 1024 66 TU3 TT3 9 6 5
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 11, true), (50, Kind.TU, 10, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s09_06_2 : segOK KP3 1616615 1024 66 TU3 TT3 9 6 10
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true)] = true := by
  decide +kernel

theorem s09_06_3 : segOK KP3 1616615 1024 66 TU3 TT3 9 6 15
    [(50, Kind.TU, 9, true), (50, Kind.TU, 8, true), (50, Kind.TU, 7, true), (50, Kind.TU, 6, true), (50, Kind.TU, 3, true)] = true := by
  decide +kernel

theorem r09_06 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 9 6 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s09_06_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_06_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_06_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_06_3 (n := 5) rfl ic h.1 (by omega)

theorem s09_07_0 : segOK KP3 1616615 1024 66 TU3 TT3 9 7 0
    [(50, Kind.TU, 9, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true)] = true := by
  decide +kernel

theorem s09_07_1 : segOK KP3 1616615 1024 66 TU3 TT3 9 7 5
    [(50, Kind.TU, 10, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s09_07_2 : segOK KP3 1616615 1024 66 TU3 TT3 9 7 10
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true)] = true := by
  decide +kernel

theorem s09_07_3 : segOK KP3 1616615 1024 66 TU3 TT3 9 7 15
    [(50, Kind.TU, 8, true), (50, Kind.TU, 7, true), (50, Kind.TU, 6, true), (50, Kind.TU, 3, true), (50, Kind.TU, 0, true)] = true := by
  decide +kernel

theorem r09_07 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 9 7 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s09_07_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_07_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_07_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_07_3 (n := 5) rfl ic h.1 (by omega)

theorem s09_08_0 : segOK KP3 1616615 1024 66 TU3 TT3 9 8 0
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s09_08_1 : segOK KP3 1616615 1024 66 TU3 TT3 9 8 5
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s09_08_2 : segOK KP3 1616615 1024 66 TU3 TT3 9 8 10
    [(50, Kind.TU, 10, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true), (50, Kind.TU, 8, true)] = true := by
  decide +kernel

theorem s09_08_3 : segOK KP3 1616615 1024 66 TU3 TT3 9 8 15
    [(50, Kind.TU, 7, true), (50, Kind.TU, 6, true), (50, Kind.TU, 4, true), (50, Kind.TU, 0, true), (50, Kind.TU, 12, true)] = true := by
  decide +kernel

theorem r09_08 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 9 8 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s09_08_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_08_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_08_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_08_3 (n := 5) rfl ic h.1 (by omega)

theorem s09_09_0 : segOK KP3 1616615 1024 66 TU3 TT3 9 9 0
    [(50, Kind.TU, 10, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, false), (50, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem s09_09_1 : segOK KP3 1616615 1024 66 TU3 TT3 9 9 5
    [(50, Kind.TU, 11, false), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s09_09_2 : segOK KP3 1616615 1024 66 TU3 TT3 9 9 10
    [(50, Kind.TU, 9, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true), (50, Kind.TU, 8, true), (50, Kind.TU, 7, true)] = true := by
  decide +kernel

theorem s09_09_3 : segOK KP3 1616615 1024 66 TU3 TT3 9 9 15
    [(50, Kind.TU, 6, true), (50, Kind.TU, 6, true), (50, Kind.TU, 3, true), (50, Kind.TU, 12, true), (50, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r09_09 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 9 9 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s09_09_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_09_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_09_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s09_09_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C3
