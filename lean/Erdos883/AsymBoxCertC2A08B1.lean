import Erdos883.AsymBoxCertP2
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 2 (`nref = 1113959`), column
`ia = 8`, rows `ib = 5..8`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s08_05_0 : segOK KP2 1113959 1024 34 TU2 TT2 8 5 0
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s08_05_1 : segOK KP2 1113959 1024 34 TU2 TT2 8 5 5
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 9, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s08_05_2 : segOK KP2 1113959 1024 34 TU2 TT2 8 5 10
    [(50, Kind.TU, 11, true), (50, Kind.TU, 12, true), (50, Kind.TU, 8, true), (50, Kind.TU, 8, true), (50, Kind.TU, 7, true)] = true := by
  decide +kernel

theorem s08_05_3 : segOK KP2 1113959 1024 34 TU2 TT2 8 5 15
    [(50, Kind.TU, 7, true), (50, Kind.TU, 6, true), (50, Kind.TU, 5, true), (50, Kind.TU, 3, false), (50, Kind.TU, 1, false)] = true := by
  decide +kernel

theorem r08_05 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 8 5 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s08_05_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s08_05_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s08_05_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s08_05_3 (n := 5) rfl ic h.1 (by omega)

theorem s08_06_0 : segOK KP2 1113959 1024 34 TU2 TT2 8 6 0
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s08_06_1 : segOK KP2 1113959 1024 34 TU2 TT2 8 6 5
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 8, true)] = true := by
  decide +kernel

theorem s08_06_2 : segOK KP2 1113959 1024 34 TU2 TT2 8 6 10
    [(50, Kind.TU, 8, true), (50, Kind.TU, 8, true), (50, Kind.TU, 8, true), (50, Kind.TU, 7, true), (50, Kind.TU, 7, true)] = true := by
  decide +kernel

theorem s08_06_3 : segOK KP2 1113959 1024 34 TU2 TT2 8 6 15
    [(50, Kind.TU, 6, true), (50, Kind.TU, 5, true), (50, Kind.TU, 4, true), (50, Kind.TU, 2, true), (50, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r08_06 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 8 6 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s08_06_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s08_06_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s08_06_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s08_06_3 (n := 5) rfl ic h.1 (by omega)

theorem s08_07_0 : segOK KP2 1113959 1024 34 TU2 TT2 8 7 0
    [(50, Kind.TU, 9, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true)] = true := by
  decide +kernel

theorem s08_07_1 : segOK KP2 1113959 1024 34 TU2 TT2 8 7 5
    [(50, Kind.TU, 10, true), (50, Kind.TU, 11, true), (50, Kind.TU, 8, true), (50, Kind.TU, 8, true), (50, Kind.TU, 8, true)] = true := by
  decide +kernel

theorem s08_07_2 : segOK KP2 1113959 1024 34 TU2 TT2 8 7 10
    [(50, Kind.TU, 8, true), (50, Kind.TU, 8, true), (50, Kind.TU, 7, true), (50, Kind.TU, 7, true), (50, Kind.TU, 7, true)] = true := by
  decide +kernel

theorem s08_07_3 : segOK KP2 1113959 1024 34 TU2 TT2 8 7 15
    [(50, Kind.TU, 6, true), (50, Kind.TU, 5, true), (50, Kind.TU, 3, true), (50, Kind.TU, 0, true), (50, Kind.TU, 12, true)] = true := by
  decide +kernel

theorem r08_07 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 8 7 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s08_07_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s08_07_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s08_07_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s08_07_3 (n := 5) rfl ic h.1 (by omega)

theorem s08_08_0 : segOK KP2 1113959 1024 34 TU2 TT2 8 8 0
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s08_08_1 : segOK KP2 1113959 1024 34 TU2 TT2 8 8 5
    [(50, Kind.TU, 11, true), (50, Kind.TU, 10, true), (50, Kind.TU, 8, true), (50, Kind.TU, 8, true), (50, Kind.TU, 8, true)] = true := by
  decide +kernel

theorem s08_08_2 : segOK KP2 1113959 1024 34 TU2 TT2 8 8 10
    [(50, Kind.TU, 8, true), (50, Kind.TU, 8, true), (50, Kind.TU, 8, true), (50, Kind.TU, 7, true), (50, Kind.TU, 7, true)] = true := by
  decide +kernel

theorem s08_08_3 : segOK KP2 1113959 1024 34 TU2 TT2 8 8 15
    [(50, Kind.TU, 6, true), (50, Kind.TU, 4, true), (50, Kind.TU, 0, true), (50, Kind.TU, 12, true), (50, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r08_08 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 8 8 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s08_08_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s08_08_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s08_08_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s08_08_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C2
