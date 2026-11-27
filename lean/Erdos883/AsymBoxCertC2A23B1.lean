import Erdos883.AsymBoxCertP2
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 2 (`nref = 1113959`), column
`ia = 23`, rows `ib = 5..9`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s23_05_0 : segOK KP2 1113959 1024 34 TU2 TT2 23 5 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_05_1 : segOK KP2 1113959 1024 34 TU2 TT2 23 5 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_05_2 : segOK KP2 1113959 1024 34 TU2 TT2 23 5 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_05_3 : segOK KP2 1113959 1024 34 TU2 TT2 23 5 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r23_05 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 23 5 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s23_05_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_05_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_05_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_05_3 (n := 5) rfl ic h.1 (by omega)

theorem s23_06_0 : segOK KP2 1113959 1024 34 TU2 TT2 23 6 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_06_1 : segOK KP2 1113959 1024 34 TU2 TT2 23 6 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_06_2 : segOK KP2 1113959 1024 34 TU2 TT2 23 6 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_06_3 : segOK KP2 1113959 1024 34 TU2 TT2 23 6 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r23_06 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 23 6 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s23_06_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_06_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_06_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_06_3 (n := 5) rfl ic h.1 (by omega)

theorem s23_07_0 : segOK KP2 1113959 1024 34 TU2 TT2 23 7 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_07_1 : segOK KP2 1113959 1024 34 TU2 TT2 23 7 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_07_2 : segOK KP2 1113959 1024 34 TU2 TT2 23 7 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_07_3 : segOK KP2 1113959 1024 34 TU2 TT2 23 7 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r23_07 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 23 7 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s23_07_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_07_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_07_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_07_3 (n := 5) rfl ic h.1 (by omega)

theorem s23_08_0 : segOK KP2 1113959 1024 34 TU2 TT2 23 8 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_08_1 : segOK KP2 1113959 1024 34 TU2 TT2 23 8 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_08_2 : segOK KP2 1113959 1024 34 TU2 TT2 23 8 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_08_3 : segOK KP2 1113959 1024 34 TU2 TT2 23 8 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r23_08 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 23 8 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s23_08_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_08_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_08_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_08_3 (n := 5) rfl ic h.1 (by omega)

theorem s23_09_0 : segOK KP2 1113959 1024 34 TU2 TT2 23 9 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_09_1 : segOK KP2 1113959 1024 34 TU2 TT2 23 9 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_09_2 : segOK KP2 1113959 1024 34 TU2 TT2 23 9 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s23_09_3 : segOK KP2 1113959 1024 34 TU2 TT2 23 9 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, false), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r23_09 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 23 9 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s23_09_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_09_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_09_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s23_09_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C2
