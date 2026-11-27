import Erdos883.AsymBoxCertP3
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 3 (`nref = 1616615`), column
`ia = 37`, rows `ib = 5..9`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s37_05_0 : segOK KP3 1616615 1024 66 TU3 TT3 37 5 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_05_1 : segOK KP3 1616615 1024 66 TU3 TT3 37 5 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_05_2 : segOK KP3 1616615 1024 66 TU3 TT3 37 5 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_05_3 : segOK KP3 1616615 1024 66 TU3 TT3 37 5 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r37_05 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 37 5 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s37_05_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_05_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_05_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_05_3 (n := 5) rfl ic h.1 (by omega)

theorem s37_06_0 : segOK KP3 1616615 1024 66 TU3 TT3 37 6 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_06_1 : segOK KP3 1616615 1024 66 TU3 TT3 37 6 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_06_2 : segOK KP3 1616615 1024 66 TU3 TT3 37 6 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_06_3 : segOK KP3 1616615 1024 66 TU3 TT3 37 6 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r37_06 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 37 6 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s37_06_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_06_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_06_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_06_3 (n := 5) rfl ic h.1 (by omega)

theorem s37_07_0 : segOK KP3 1616615 1024 66 TU3 TT3 37 7 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_07_1 : segOK KP3 1616615 1024 66 TU3 TT3 37 7 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_07_2 : segOK KP3 1616615 1024 66 TU3 TT3 37 7 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_07_3 : segOK KP3 1616615 1024 66 TU3 TT3 37 7 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r37_07 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 37 7 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s37_07_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_07_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_07_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_07_3 (n := 5) rfl ic h.1 (by omega)

theorem s37_08_0 : segOK KP3 1616615 1024 66 TU3 TT3 37 8 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_08_1 : segOK KP3 1616615 1024 66 TU3 TT3 37 8 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_08_2 : segOK KP3 1616615 1024 66 TU3 TT3 37 8 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_08_3 : segOK KP3 1616615 1024 66 TU3 TT3 37 8 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r37_08 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 37 8 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s37_08_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_08_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_08_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_08_3 (n := 5) rfl ic h.1 (by omega)

theorem s37_09_0 : segOK KP3 1616615 1024 66 TU3 TT3 37 9 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_09_1 : segOK KP3 1616615 1024 66 TU3 TT3 37 9 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_09_2 : segOK KP3 1616615 1024 66 TU3 TT3 37 9 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_09_3 : segOK KP3 1616615 1024 66 TU3 TT3 37 9 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r37_09 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 37 9 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s37_09_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_09_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_09_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s37_09_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C3
