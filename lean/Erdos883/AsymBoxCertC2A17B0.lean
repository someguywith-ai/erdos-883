import Erdos883.AsymBoxCertP2
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 2 (`nref = 1113959`), column
`ia = 17`, rows `ib = 0..4`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s17_00_0 : segOK KP2 1113959 1024 34 TU2 TT2 17 0 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_00_1 : segOK KP2 1113959 1024 34 TU2 TT2 17 0 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_00_2 : segOK KP2 1113959 1024 34 TU2 TT2 17 0 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_00_3 : segOK KP2 1113959 1024 34 TU2 TT2 17 0 15
    [(50, Kind.TU, 11, true), (50, Kind.UU, 10, true), (50, Kind.UU, 10, true), (50, Kind.UU, 10, true), (50, Kind.UU, 10, true)] = true := by
  decide +kernel

theorem r17_00 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 17 0 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s17_00_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_00_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_00_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_00_3 (n := 5) rfl ic h.1 (by omega)

theorem s17_01_0 : segOK KP2 1113959 1024 34 TU2 TT2 17 1 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_01_1 : segOK KP2 1113959 1024 34 TU2 TT2 17 1 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_01_2 : segOK KP2 1113959 1024 34 TU2 TT2 17 1 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_01_3 : segOK KP2 1113959 1024 34 TU2 TT2 17 1 15
    [(50, Kind.TU, 11, true), (50, Kind.UU, 10, true), (50, Kind.UU, 10, true), (50, Kind.UU, 10, true), (50, Kind.UU, 10, true)] = true := by
  decide +kernel

theorem r17_01 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 17 1 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s17_01_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_01_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_01_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_01_3 (n := 5) rfl ic h.1 (by omega)

theorem s17_02_0 : segOK KP2 1113959 1024 34 TU2 TT2 17 2 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_02_1 : segOK KP2 1113959 1024 34 TU2 TT2 17 2 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_02_2 : segOK KP2 1113959 1024 34 TU2 TT2 17 2 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_02_3 : segOK KP2 1113959 1024 34 TU2 TT2 17 2 15
    [(50, Kind.UU, 11, true), (50, Kind.UU, 10, true), (50, Kind.UU, 10, true), (50, Kind.UU, 10, true), (50, Kind.UU, 9, true)] = true := by
  decide +kernel

theorem r17_02 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 17 2 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s17_02_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_02_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_02_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_02_3 (n := 5) rfl ic h.1 (by omega)

theorem s17_03_0 : segOK KP2 1113959 1024 34 TU2 TT2 17 3 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_03_1 : segOK KP2 1113959 1024 34 TU2 TT2 17 3 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_03_2 : segOK KP2 1113959 1024 34 TU2 TT2 17 3 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_03_3 : segOK KP2 1113959 1024 34 TU2 TT2 17 3 15
    [(50, Kind.UU, 11, true), (50, Kind.UU, 10, true), (50, Kind.UU, 10, true), (50, Kind.UU, 9, true), (50, Kind.TU, 4, true)] = true := by
  decide +kernel

theorem r17_03 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 17 3 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s17_03_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_03_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_03_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_03_3 (n := 5) rfl ic h.1 (by omega)

theorem s17_04_0 : segOK KP2 1113959 1024 34 TU2 TT2 17 4 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_04_1 : segOK KP2 1113959 1024 34 TU2 TT2 17 4 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s17_04_2 : segOK KP2 1113959 1024 34 TU2 TT2 17 4 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem s17_04_3 : segOK KP2 1113959 1024 34 TU2 TT2 17 4 15
    [(50, Kind.UU, 11, true), (50, Kind.UU, 10, true), (50, Kind.UU, 9, true), (50, Kind.UU, 9, true), (50, Kind.TU, 4, true)] = true := by
  decide +kernel

theorem r17_04 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 17 4 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s17_04_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_04_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_04_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s17_04_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C2
