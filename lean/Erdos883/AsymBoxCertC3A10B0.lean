import Erdos883.AsymBoxCertP3
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 3 (`nref = 1616615`), column
`ia = 10`, rows `ib = 0..4`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s10_00_0 : segOK KP3 1616615 1024 66 TU3 TT3 10 0 0
    [(50, Kind.TU, 1, true), (50, Kind.TU, 1, true), (50, Kind.TU, 8, true), (50, Kind.TU, 5, true), (50, Kind.TU, 4, true)] = true := by
  decide +kernel

theorem s10_00_1 : segOK KP3 1616615 1024 66 TU3 TT3 10 0 5
    [(50, Kind.TU, 3, true), (50, Kind.TU, 3, true), (50, Kind.TU, 6, true), (50, Kind.TU, 11, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s10_00_2 : segOK KP3 1616615 1024 66 TU3 TT3 10 0 10
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_00_3 : segOK KP3 1616615 1024 66 TU3 TT3 10 0 15
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem r10_00 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 10 0 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s10_00_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_00_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_00_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_00_3 (n := 5) rfl ic h.1 (by omega)

theorem s10_01_0 : segOK KP3 1616615 1024 66 TU3 TT3 10 1 0
    [(50, Kind.TU, 1, true), (50, Kind.TU, 1, true), (50, Kind.TU, 8, true), (50, Kind.TU, 5, true), (50, Kind.TU, 4, true)] = true := by
  decide +kernel

theorem s10_01_1 : segOK KP3 1616615 1024 66 TU3 TT3 10 1 5
    [(50, Kind.TU, 3, true), (50, Kind.TU, 3, true), (50, Kind.TU, 6, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s10_01_2 : segOK KP3 1616615 1024 66 TU3 TT3 10 1 10
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_01_3 : segOK KP3 1616615 1024 66 TU3 TT3 10 1 15
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem r10_01 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 10 1 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s10_01_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_01_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_01_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_01_3 (n := 5) rfl ic h.1 (by omega)

theorem s10_02_0 : segOK KP3 1616615 1024 66 TU3 TT3 10 2 0
    [(50, Kind.TU, 1, true), (50, Kind.TU, 1, true), (50, Kind.TU, 8, true), (50, Kind.TU, 5, true), (50, Kind.TU, 4, true)] = true := by
  decide +kernel

theorem s10_02_1 : segOK KP3 1616615 1024 66 TU3 TT3 10 2 5
    [(50, Kind.TU, 3, true), (50, Kind.TU, 4, true), (50, Kind.TU, 6, true), (50, Kind.TU, 10, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_02_2 : segOK KP3 1616615 1024 66 TU3 TT3 10 2 10
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_02_3 : segOK KP3 1616615 1024 66 TU3 TT3 10 2 15
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 4, true), (50, Kind.TU, 3, false)] = true := by
  decide +kernel

theorem r10_02 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 10 2 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s10_02_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_02_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_02_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_02_3 (n := 5) rfl ic h.1 (by omega)

theorem s10_03_0 : segOK KP3 1616615 1024 66 TU3 TT3 10 3 0
    [(50, Kind.TU, 1, true), (50, Kind.TU, 1, true), (50, Kind.TU, 8, true), (50, Kind.TU, 5, true), (50, Kind.TU, 4, true)] = true := by
  decide +kernel

theorem s10_03_1 : segOK KP3 1616615 1024 66 TU3 TT3 10 3 5
    [(50, Kind.TU, 3, true), (50, Kind.TU, 7, true), (50, Kind.TU, 10, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_03_2 : segOK KP3 1616615 1024 66 TU3 TT3 10 3 10
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_03_3 : segOK KP3 1616615 1024 66 TU3 TT3 10 3 15
    [(50, Kind.TU, 11, true), (50, Kind.TU, 5, true), (50, Kind.TU, 3, true), (50, Kind.TU, 3, false), (50, Kind.TU, 2, false)] = true := by
  decide +kernel

theorem r10_03 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 10 3 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s10_03_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_03_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_03_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_03_3 (n := 5) rfl ic h.1 (by omega)

theorem s10_04_0 : segOK KP3 1616615 1024 66 TU3 TT3 10 4 0
    [(50, Kind.TU, 1, true), (50, Kind.TU, 1, true), (50, Kind.TU, 8, true), (50, Kind.TU, 5, true), (50, Kind.TU, 4, true)] = true := by
  decide +kernel

theorem s10_04_1 : segOK KP3 1616615 1024 66 TU3 TT3 10 4 5
    [(50, Kind.TU, 3, true), (50, Kind.TU, 6, true), (50, Kind.TU, 10, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_04_2 : segOK KP3 1616615 1024 66 TU3 TT3 10 4 10
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 5, true)] = true := by
  decide +kernel

theorem s10_04_3 : segOK KP3 1616615 1024 66 TU3 TT3 10 4 15
    [(50, Kind.TU, 4, false), (50, Kind.TU, 4, true), (50, Kind.TU, 4, false), (50, Kind.TU, 11, true), (50, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r10_04 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 10 4 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s10_04_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_04_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_04_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s10_04_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C3
