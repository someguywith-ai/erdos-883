import Erdos883.AsymBoxCertP2
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 2 (`nref = 1113959`), column
`ia = 25`, rows `ib = 0..4`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s25_00_0 : segOK KP2 1113959 1024 34 TU2 TT2 25 0 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_00_1 : segOK KP2 1113959 1024 34 TU2 TT2 25 0 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_00_2 : segOK KP2 1113959 1024 34 TU2 TT2 25 0 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_00_3 : segOK KP2 1113959 1024 34 TU2 TT2 25 0 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r25_00 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 25 0 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s25_00_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_00_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_00_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_00_3 (n := 5) rfl ic h.1 (by omega)

theorem s25_01_0 : segOK KP2 1113959 1024 34 TU2 TT2 25 1 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_01_1 : segOK KP2 1113959 1024 34 TU2 TT2 25 1 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_01_2 : segOK KP2 1113959 1024 34 TU2 TT2 25 1 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_01_3 : segOK KP2 1113959 1024 34 TU2 TT2 25 1 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r25_01 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 25 1 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s25_01_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_01_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_01_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_01_3 (n := 5) rfl ic h.1 (by omega)

theorem s25_02_0 : segOK KP2 1113959 1024 34 TU2 TT2 25 2 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_02_1 : segOK KP2 1113959 1024 34 TU2 TT2 25 2 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_02_2 : segOK KP2 1113959 1024 34 TU2 TT2 25 2 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_02_3 : segOK KP2 1113959 1024 34 TU2 TT2 25 2 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r25_02 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 25 2 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s25_02_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_02_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_02_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_02_3 (n := 5) rfl ic h.1 (by omega)

theorem s25_03_0 : segOK KP2 1113959 1024 34 TU2 TT2 25 3 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_03_1 : segOK KP2 1113959 1024 34 TU2 TT2 25 3 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_03_2 : segOK KP2 1113959 1024 34 TU2 TT2 25 3 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_03_3 : segOK KP2 1113959 1024 34 TU2 TT2 25 3 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r25_03 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 25 3 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s25_03_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_03_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_03_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_03_3 (n := 5) rfl ic h.1 (by omega)

theorem s25_04_0 : segOK KP2 1113959 1024 34 TU2 TT2 25 4 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_04_1 : segOK KP2 1113959 1024 34 TU2 TT2 25 4 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_04_2 : segOK KP2 1113959 1024 34 TU2 TT2 25 4 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_04_3 : segOK KP2 1113959 1024 34 TU2 TT2 25 4 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r25_04 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 25 4 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s25_04_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_04_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_04_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_04_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C2
