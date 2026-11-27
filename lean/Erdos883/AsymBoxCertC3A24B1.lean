import Erdos883.AsymBoxCertP3
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 3 (`nref = 1616615`), column
`ia = 24`, rows `ib = 5..9`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s24_05_0 : segOK KP3 1616615 1024 66 TU3 TT3 24 5 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_05_1 : segOK KP3 1616615 1024 66 TU3 TT3 24 5 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_05_2 : segOK KP3 1616615 1024 66 TU3 TT3 24 5 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_05_3 : segOK KP3 1616615 1024 66 TU3 TT3 24 5 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r24_05 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 24 5 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s24_05_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_05_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_05_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_05_3 (n := 5) rfl ic h.1 (by omega)

theorem s24_06_0 : segOK KP3 1616615 1024 66 TU3 TT3 24 6 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_06_1 : segOK KP3 1616615 1024 66 TU3 TT3 24 6 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_06_2 : segOK KP3 1616615 1024 66 TU3 TT3 24 6 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_06_3 : segOK KP3 1616615 1024 66 TU3 TT3 24 6 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r24_06 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 24 6 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s24_06_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_06_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_06_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_06_3 (n := 5) rfl ic h.1 (by omega)

theorem s24_07_0 : segOK KP3 1616615 1024 66 TU3 TT3 24 7 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_07_1 : segOK KP3 1616615 1024 66 TU3 TT3 24 7 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_07_2 : segOK KP3 1616615 1024 66 TU3 TT3 24 7 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_07_3 : segOK KP3 1616615 1024 66 TU3 TT3 24 7 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r24_07 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 24 7 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s24_07_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_07_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_07_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_07_3 (n := 5) rfl ic h.1 (by omega)

theorem s24_08_0 : segOK KP3 1616615 1024 66 TU3 TT3 24 8 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_08_1 : segOK KP3 1616615 1024 66 TU3 TT3 24 8 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_08_2 : segOK KP3 1616615 1024 66 TU3 TT3 24 8 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_08_3 : segOK KP3 1616615 1024 66 TU3 TT3 24 8 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r24_08 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 24 8 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s24_08_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_08_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_08_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_08_3 (n := 5) rfl ic h.1 (by omega)

theorem s24_09_0 : segOK KP3 1616615 1024 66 TU3 TT3 24 9 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_09_1 : segOK KP3 1616615 1024 66 TU3 TT3 24 9 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_09_2 : segOK KP3 1616615 1024 66 TU3 TT3 24 9 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s24_09_3 : segOK KP3 1616615 1024 66 TU3 TT3 24 9 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r24_09 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 24 9 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s24_09_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_09_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_09_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s24_09_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C3
